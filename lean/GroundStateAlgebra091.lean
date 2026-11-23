/-
  Packet 091 lane B — the finite weighted ground-state identity.

  Pure algebra in free real variables.  This module deliberately imports NOTHING
  from the packet: `h, s, y i, d i` are unconstrained reals subject only to
  `0 < h`, `h < 1`, `0 < s` and `s ^ 2 = 1 - h ^ 2`.  The `du i` of the frozen
  contract have already been replaced by the quotient-rule expression
  `(d i * f i - y i * f' i) / (f i) ^ 2`; discharging that premise is the
  parent's job, not an assumption made here.

  The statement is the frozen seam `E - R = S'` of the plan's contract, with the
  literal Gram weights (1,2,2), the literal seed `f = (2h, h^2, h*s)` and all six
  signed entries of the literal matrix `M`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace KWFamilyI091Algebra

/-- Reduction of the weighted squared quotient derivative in coordinate 0. -/
theorem red0 {h y0 d0 : ℝ} (hh0 : 0 < h) :
    1 * (1 - h ^ 2) * (2 * h) ^ 2 * ((d0 * (2 * h) - y0 * 2) / (2 * h) ^ 2) ^ 2
      = (1 - h ^ 2) * (d0 * h - y0) ^ 2 / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt hh0
  field_simp
  ring

/-- Reduction of the weighted squared quotient derivative in coordinate 1. -/
theorem red1 {h y1 d1 : ℝ} (hh0 : 0 < h) :
    2 * (1 - h ^ 2) * (h ^ 2) ^ 2 * ((d1 * h ^ 2 - y1 * (2 * h)) / (h ^ 2) ^ 2) ^ 2
      = 2 * (1 - h ^ 2) * (d1 * h - 2 * y1) ^ 2 / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt hh0
  field_simp
  ring

/-- Reduction of the weighted squared quotient derivative in coordinate 2;
    this is the only one that consumes `s ^ 2 = 1 - h ^ 2`. -/
theorem red2 {h s y2 d2 : ℝ} (hh0 : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2) :
    2 * (1 - h ^ 2) * (h * s) ^ 2 * ((d2 * (h * s) - y2 * ((1 - 2 * h ^ 2) / s)) / (h * s) ^ 2) ^ 2
      = 2 * (d2 * h * (1 - h ^ 2) - y2 * (1 - 2 * h ^ 2)) ^ 2 / (h ^ 2 * (1 - h ^ 2)) := by
  have hne : h ≠ 0 := ne_of_gt hh0
  have hsne : s ≠ 0 := ne_of_gt hs
  have h1 : (1 : ℝ) - h ^ 2 = s ^ 2 := hs2.symm
  rw [h1]
  field_simp
  ring

/-- Reduction of the `(0,1)` off-diagonal difference square. -/
theorem red01 {h y0 y1 : ℝ} (hh0 : 0 < h) :
    (4 * h) * (2 * h) * h ^ 2 * (y0 / (2 * h) - y1 / h ^ 2) ^ 2
      = 2 * (y0 * h - 2 * y1) ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt hh0
  field_simp
  ring

/-- Reduction of the `(0,2)` off-diagonal difference square.  The last summand is
    the term whose single odd power of `s` cancels against the `M 0 2` entry. -/
theorem red02 {h s y0 y2 : ℝ} (hh0 : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2) :
    (4 * s * (1 + h ^ 2) / h ^ 2) * (2 * h) * (h * s) * (y0 / (2 * h) - y2 / (h * s)) ^ 2
      = 2 * (1 + h ^ 2) * (y0 ^ 2 * (1 - h ^ 2) + 4 * y2 ^ 2) / h ^ 2
        - 8 * (1 + h ^ 2) * y0 * y2 * s / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt hh0
  have hsne : s ≠ 0 := ne_of_gt hs
  have h1 : (1 : ℝ) - h ^ 2 = s ^ 2 := hs2.symm
  rw [h1]
  field_simp
  ring

/-- Reduction of the `(1,2)` off-diagonal difference square.  The last summand is
    the term whose single odd power of `s` cancels against the `M 1 2` entry. -/
theorem red12 {h s y1 y2 : ℝ} (hh0 : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2) :
    (8 * h * s) * h ^ 2 * (h * s) * (y1 / h ^ 2 - y2 / (h * s)) ^ 2
      = 8 * (y1 ^ 2 * (1 - h ^ 2) + h ^ 2 * y2 ^ 2) - 16 * h * y1 * y2 * s := by
  have hne : h ≠ 0 := ne_of_gt hh0
  have hsne : s ≠ 0 := ne_of_gt hs
  have h1 : (1 : ℝ) - h ^ 2 = s ^ 2 := hs2.symm
  rw [h1]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- The frozen family-I ground-state identity: the whole signed energy density
    minus the ground-state remainder equals the derivative of the boundary form
    `S`.  Nothing here is assumed about the sign of either side. -/
theorem groundstate_algebra091
    {h s y0 y1 y2 d0 d1 d2 : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2) :
    ((1 - h ^ 2) * (1 * d0 ^ 2 + 2 * d1 ^ 2 + 2 * d2 ^ 2)
      + (2 * (1 - h ^ 2) / h ^ 2 * y0 ^ 2
          + (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 * y1 ^ 2
          + (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) * y2 ^ 2
          + 2 * (-4 * h) * y0 * y1
          + 2 * (-4 * s * (1 + h ^ 2) / h ^ 2) * y0 * y2
          + 2 * (-8 * h * s) * y1 * y2))
    - ((1 * (1 - h ^ 2) * (2 * h) ^ 2 * ((d0 * (2 * h) - y0 * 2) / (2 * h) ^ 2) ^ 2
        + 2 * (1 - h ^ 2) * (h ^ 2) ^ 2 * ((d1 * h ^ 2 - y1 * (2 * h)) / (h ^ 2) ^ 2) ^ 2
        + 2 * (1 - h ^ 2) * (h * s) ^ 2
            * ((d2 * (h * s) - y2 * ((1 - 2 * h ^ 2) / s)) / (h * s) ^ 2) ^ 2)
      + ((4 * h) * (2 * h) * h ^ 2 * (y0 / (2 * h) - y1 / h ^ 2) ^ 2
        + (4 * s * (1 + h ^ 2) / h ^ 2) * (2 * h) * (h * s) * (y0 / (2 * h) - y2 / (h * s)) ^ 2
        + (8 * h * s) * h ^ 2 * (h * s) * (y1 / h ^ 2 - y2 / (h * s)) ^ 2))
    = ((-1 / h ^ 2 - 1) * y0 ^ 2 + 2 * ((1 - h ^ 2) / h) * y0 * d0
      + (-4 / h ^ 2 - 4) * y1 ^ 2 + 2 * (4 * (1 - h ^ 2) / h) * y1 * d1
      + (-2 / h ^ 2 - 4) * y2 ^ 2 + 2 * (2 * (1 - 2 * h ^ 2) / h) * y2 * d2) := by
  have hne : h ≠ 0 := ne_of_gt hh0
  have hsne : s ≠ 0 := ne_of_gt hs
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 hsne
  rw [red0 hh0, red1 hh0, red2 hh0 hs hs2, red01 hh0, red02 hh0 hs hs2, red12 hh0 hs hs2]
  field_simp
  ring

/-- Four nonnegative summands add to a nonnegative number. -/
theorem four_terms_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a + b + c + d := by
  exact add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd

end KWFamilyI091Algebra

#print axioms KWFamilyI091Algebra.groundstate_algebra091
