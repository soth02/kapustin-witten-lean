import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Input2B2Potential575

theorem real_bounds (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (13 / 4 : ℝ) ≤ (k + 1 / 2) ^ 2 +
        ((k + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 -
        (k + 1 - 1 / b ^ 2) ∧
    (13 / 4 : ℝ) ≤ (k + 1 / 2) ^ 2 +
        ((k + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 +
        (k + 2 - 1 / b ^ 2) := by
  let r := Real.sqrt (1 - b ^ 2)
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have hbs : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hr : 0 < r := Real.sqrt_pos.2 hbs
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrs : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (le_of_lt hbs)
  have hp (n : Nat) : r ^ (2 * n) = (1 - b ^ 2) ^ n := by
    rw [pow_mul, hrs]
  have id1 : (k + 1 / 2) ^ 2 + ((k + 2) * b / r + r / b) ^ 2 -
      (k + 1 - 1 / b ^ 2) =
      (k + 1) ^ 2 + 13 / 4 + ((k + 2) * b / r) ^ 2 + 2 * (r / b) ^ 2 := by
    field_simp [hb0, hr0]
    ring_nf
    simp only [show r ^ 8 = (1 - b ^ 2) ^ 4 from hp 4,
      show r ^ 6 = (1 - b ^ 2) ^ 3 from hp 3,
      show r ^ 4 = (1 - b ^ 2) ^ 2 from hp 2, hrs]
    ring
  have id2 : (k + 1 / 2) ^ 2 + ((k + 3) * b / r + r / b) ^ 2 +
      (k + 2 - 1 / b ^ 2) =
      (k + 2) ^ 2 + 13 / 4 + ((k + 3) * b / r) ^ 2 := by
    field_simp [hb0, hr0]
    ring_nf
    simp only [show r ^ 8 = (1 - b ^ 2) ^ 4 from hp 4,
      show r ^ 6 = (1 - b ^ 2) ^ 3 from hp 3,
      show r ^ 4 = (1 - b ^ 2) ^ 2 from hp 2, hrs]
    ring
  change _ ≤ (k + 1 / 2) ^ 2 + ((k + 2) * b / r + r / b) ^ 2 - _ ∧
    _ ≤ (k + 1 / 2) ^ 2 + ((k + 3) * b / r + r / b) ^ 2 + _
  rw [id1, id2]
  constructor
  · nlinarith [sq_nonneg (k + 1), sq_nonneg ((k + 2) * b / r), sq_nonneg (r / b)]
  · nlinarith [sq_nonneg (k + 2), sq_nonneg ((k + 3) * b / r)]

theorem b2_potential_bounds (k : ℤ) (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
        (((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 -
        ((k : ℝ) + 1 - 1 / b ^ 2) ∧
    (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
        (((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 +
        ((k : ℝ) + 2 - 1 / b ^ 2) := by
  exact real_bounds (k : ℝ) b hb

end Input2B2Potential575
