import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packet 095 : the elementary two-coordinate positivity rule

`two_nonneg095` is the division-free square completion named in the frozen plan:
`a * q = (a*z0 + b*z1)^2 + (a*d - b^2) * z1^2`, so `0 < a` and `0 <= a*d - b^2`
give `0 <= q`.  `sym_pair_nonneg095` is the sum/difference specialisation used
for the eight pair blocks, whose cleared diagonals are equal.
-/

set_option autoImplicit false

namespace KWRemaining095

/-- Square completion: `a * q = (a*z0 + b*z1)^2 + (a*d - b^2)*z1^2`. -/
theorem sq_completion095 (a b d z0 z1 : ℝ) :
    a * (a * z0 ^ 2 + 2 * (b * (z0 * z1)) + d * z1 ^ 2)
      = (a * z0 + b * z1) ^ 2 + (a * d - b ^ 2) * z1 ^ 2 := by ring

/-- The frozen two-coordinate positivity rule: no division, no spectral theory. -/
theorem two_nonneg095 (a b d z0 z1 : ℝ) (ha : 0 < a) (hdet : 0 ≤ a * d - b ^ 2) :
    0 ≤ a * z0 ^ 2 + 2 * (b * (z0 * z1)) + d * z1 ^ 2 := by
  have hkey := sq_completion095 a b d z0 z1
  have h1 : (0:ℝ) ≤ (a * z0 + b * z1) ^ 2 := sq_nonneg _
  have h2 : (0:ℝ) ≤ (a * d - b ^ 2) * z1 ^ 2 := mul_nonneg hdet (sq_nonneg _)
  nlinarith [hkey, h1, h2]

/-- Sum/difference rule for a symmetric pair form with equal diagonal entries. -/
theorem sym_pair_nonneg095 (a b z0 z1 : ℝ) (hp : 0 ≤ a + b) (hm : 0 ≤ a - b) :
    0 ≤ a * z0 ^ 2 + 2 * (b * (z0 * z1)) + a * z1 ^ 2 := by
  have h1 : (0:ℝ) ≤ (a + b) * (z0 + z1) ^ 2 := mul_nonneg hp (sq_nonneg _)
  have h2 : (0:ℝ) ≤ (a - b) * (z0 - z1) ^ 2 := mul_nonneg hm (sq_nonneg _)
  nlinarith [h1, h2]

/-- Literal factor-two sum/difference split of a `[[U,V],[V,U]]` quartet form,
`U = [[a,b],[b,d]]`, `V = diag c e`. -/
theorem quartet_split095 (a b d c e z0 z1 z2 z3 : ℝ) :
    2 * (a * z0 ^ 2 + 2 * (b * (z0 * z1)) + d * z1 ^ 2
          + a * z2 ^ 2 + 2 * (b * (z2 * z3)) + d * z3 ^ 2
          + 2 * (c * (z0 * z2)) + 2 * (e * (z1 * z3)))
      = ((a + c) * (z0 + z2) ^ 2 + 2 * (b * ((z0 + z2) * (z1 + z3)))
            + (d + e) * (z1 + z3) ^ 2)
        + ((a - c) * (z0 - z2) ^ 2 + 2 * (b * ((z0 - z2) * (z1 - z3)))
            + (d - e) * (z1 - z3) ^ 2) := by ring

/-- Divide out a strictly positive clearing scalar. -/
theorem of_scaled095 (t q : ℝ) (ht : 0 < t) (h : 0 ≤ t * q) : 0 ≤ q := by
  by_contra hq
  push_neg at hq
  nlinarith [mul_pos ht (neg_pos.mpr hq)]

end KWRemaining095
