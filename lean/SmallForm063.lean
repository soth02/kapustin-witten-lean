/-
Packet 063 (parent): scalar completion-of-squares lemmas for two- and three-variable quadratic forms.
Only explicit denominators (`a`, `a*d - b^2`) are used; no spectral infrastructure.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace KWResidual063

/-- Two-variable quadratic form `a u² + 2 b u v + d v²`. -/
noncomputable def Q2 (a b d u v : ℝ) : ℝ := a * u ^ 2 + 2 * b * u * v + d * v ^ 2

/-- Three-variable quadratic form with the symmetric coefficient convention. -/
noncomputable def Q3 (a b c d e f u v w : ℝ) : ℝ :=
  a * u ^ 2 + 2 * b * u * v + 2 * c * u * w + d * v ^ 2 + 2 * e * v * w + f * w ^ 2

theorem Q2_square (a b d u v : ℝ) (ha : a ≠ 0) :
    Q2 a b d u v = a * (u + (b / a) * v) ^ 2 + ((a * d - b ^ 2) / a) * v ^ 2 := by
  unfold Q2
  field_simp
  ring

theorem Q2_nonneg (a b d u v : ℝ) (ha : 0 < a) (hD : 0 ≤ a * d - b ^ 2) : 0 ≤ Q2 a b d u v := by
  rw [Q2_square a b d u v ha.ne']
  exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg (div_nonneg hD ha.le) (sq_nonneg _))

theorem Q3_square (a b c d e f u v w : ℝ) (ha : a ≠ 0) (hD2 : a * d - b ^ 2 ≠ 0) :
    Q3 a b c d e f u v w
      = a * (u + (b / a) * v + (c / a) * w) ^ 2
        + ((a * d - b ^ 2) / a) * (v + ((a * e - b * c) / (a * d - b ^ 2)) * w) ^ 2
        + ((a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) / (a * d - b ^ 2)) * w ^ 2 := by
  unfold Q3
  field_simp
  ring

theorem Q3_nonneg (a b c d e f u v w : ℝ) (ha : 0 < a) (hD2 : 0 < a * d - b ^ 2)
    (hD3 : 0 ≤ a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) :
    0 ≤ Q3 a b c d e f u v w := by
  rw [Q3_square a b c d e f u v w ha.ne' hD2.ne']
  exact add_nonneg (add_nonneg (mul_nonneg ha.le (sq_nonneg _))
    (mul_nonneg (div_nonneg hD2.le ha.le) (sq_nonneg _))) (mul_nonneg (div_nonneg hD3 hD2.le) (sq_nonneg _))

/-- A predicate on `Fin 14` from its 14 literal instances (fast: `assumption`, PI-015). -/
theorem fin14_forall063 {P : Fin 14 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) : ∀ b, P b := by
  intro b
  fin_cases b <;> assumption

end KWResidual063
