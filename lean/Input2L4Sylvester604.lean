import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators

namespace Input2L4Sylvester604

/-! Helper lemmas (scalar form). Schur-complement proof of Sylvester sufficiency with a nonstrict last minor. -/

/-- 2x2 step: `0 < s22` and `0 ≤ s22*s33 - s23^2` give a nonnegative binary quadratic form. -/
theorem psd2 (s22 s23 s33 z2 z3 : ℝ) (h1 : 0 < s22) (h2 : 0 ≤ s22 * s33 - s23 ^ 2) :
    0 ≤ s22 * z2 ^ 2 + 2 * s23 * z2 * z3 + s33 * z3 ^ 2 := by
  have key : s22 * (s22 * z2 ^ 2 + 2 * s23 * z2 * z3 + s33 * z3 ^ 2) =
      (s22 * z2 + s23 * z3) ^ 2 + (s22 * s33 - s23 ^ 2) * z3 ^ 2 := by ring
  refine nonneg_of_mul_nonneg_right ?_ h1
  rw [key]
  exact add_nonneg (sq_nonneg _) (mul_nonneg h2 (sq_nonneg _))

/-- 3x3 step (Schur complement of the (1,1) entry, then `psd2`). -/
theorem psd3 (u11 u12 u13 u22 u23 u33 z1 z2 z3 : ℝ) (h1 : 0 < u11) (h2 : 0 < u11 * u22 - u12 ^ 2)
    (h3 : 0 ≤ u11 * (u22 * u33 - u23 ^ 2) - u12 * (u12 * u33 - u23 * u13) +
      u13 * (u12 * u23 - u22 * u13)) :
    0 ≤ u11 * z1 ^ 2 + u22 * z2 ^ 2 + u33 * z3 ^ 2 + 2 * u12 * z1 * z2 + 2 * u13 * z1 * z3 +
      2 * u23 * z2 * z3 := by
  have hs : 0 ≤ (u11 * u22 - u12 ^ 2) * (u11 * u33 - u13 ^ 2) - (u11 * u23 - u12 * u13) ^ 2 := by
    have e : (u11 * u22 - u12 ^ 2) * (u11 * u33 - u13 ^ 2) - (u11 * u23 - u12 * u13) ^ 2 =
        u11 * (u11 * (u22 * u33 - u23 ^ 2) - u12 * (u12 * u33 - u23 * u13) +
          u13 * (u12 * u23 - u22 * u13)) := by ring
    rw [e]
    exact mul_nonneg h1.le h3
  have hQ2 := psd2 (u11 * u22 - u12 ^ 2) (u11 * u23 - u12 * u13) (u11 * u33 - u13 ^ 2) z2 z3 h2 hs
  have key : u11 * (u11 * z1 ^ 2 + u22 * z2 ^ 2 + u33 * z3 ^ 2 + 2 * u12 * z1 * z2 + 2 * u13 * z1 * z3 +
      2 * u23 * z2 * z3) = (u11 * z1 + u12 * z2 + u13 * z3) ^ 2 +
      ((u11 * u22 - u12 ^ 2) * z2 ^ 2 + 2 * (u11 * u23 - u12 * u13) * z2 * z3 +
        (u11 * u33 - u13 ^ 2) * z3 ^ 2) := by ring
  refine nonneg_of_mul_nonneg_right ?_ h1
  rw [key]
  exact add_nonneg (sq_nonneg _) hQ2

/-- Schur step 1 (informative control (ii)): `a * Q(y) = L0^2 + Q1(y1, y2, y3)` with
`q_ij = a p_ij - p_0i p_0j`. -/
theorem schur_step1 (p00 p01 p02 p03 p11 p12 p13 p22 p23 p33 y0 y1 y2 y3 : ℝ) :
    p00 * (p00 * y0 ^ 2 + p11 * y1 ^ 2 + p22 * y2 ^ 2 + p33 * y3 ^ 2 + 2 * p01 * y0 * y1 +
      2 * p02 * y0 * y2 + 2 * p03 * y0 * y3 + 2 * p12 * y1 * y2 + 2 * p13 * y1 * y3 + 2 * p23 * y2 * y3) =
    (p00 * y0 + p01 * y1 + p02 * y2 + p03 * y3) ^ 2 +
      ((p00 * p11 - p01 ^ 2) * y1 ^ 2 + (p00 * p22 - p02 ^ 2) * y2 ^ 2 + (p00 * p33 - p03 ^ 2) * y3 ^ 2 +
        2 * (p00 * p12 - p01 * p02) * y1 * y2 + 2 * (p00 * p13 - p01 * p03) * y1 * y3 +
        2 * (p00 * p23 - p02 * p03) * y2 * y3) := by ring

/-- Minor identity: `q11 q22 - q12^2 = a * D3`. -/
theorem minor3_identity (p00 p01 p02 p11 p12 p22 : ℝ) :
    (p00 * p11 - p01 ^ 2) * (p00 * p22 - p02 ^ 2) - (p00 * p12 - p01 * p02) ^ 2 =
      p00 * (p00 * (p11 * p22 - p12 ^ 2) - p01 * (p01 * p22 - p12 * p02) +
      p02 * (p01 * p12 - p11 * p02)) := by ring

/-- Minor identity: `det(q) = a^2 * D4`. -/
theorem minor4_identity (p00 p01 p02 p03 p11 p12 p13 p22 p23 p33 : ℝ) :
    (p00 * p11 - p01 ^ 2) * ((p00 * p22 - p02 ^ 2) * (p00 * p33 - p03 ^ 2) - (p00 * p23 - p02 * p03) ^ 2) -
      (p00 * p12 - p01 * p02) * ((p00 * p12 - p01 * p02) * (p00 * p33 - p03 ^ 2) -
        (p00 * p23 - p02 * p03) * (p00 * p13 - p01 * p03)) +
      (p00 * p13 - p01 * p03) * ((p00 * p12 - p01 * p02) * (p00 * p23 - p02 * p03) -
        (p00 * p22 - p02 ^ 2) * (p00 * p13 - p01 * p03)) =
      p00 ^ 2 * (p00 * (p11 * (p22 * p33 - p23 ^ 2) - p12 * (p12 * p33 - p23 * p13) +
        p13 * (p12 * p23 - p22 * p13)) -
      p01 * (p01 * (p22 * p33 - p23 ^ 2) - p12 * (p02 * p33 - p23 * p03) +
        p13 * (p02 * p23 - p22 * p03)) +
      p02 * (p01 * (p12 * p33 - p23 * p13) - p11 * (p02 * p33 - p23 * p03) +
        p13 * (p02 * p13 - p12 * p03)) -
      p03 * (p01 * (p12 * p23 - p22 * p13) - p11 * (p02 * p23 - p22 * p03) +
        p12 * (p02 * p13 - p12 * p03))) := by ring

/-- Scalar form of the main theorem; hypotheses h3/h4 are the skeleton's under `p i j ↦ pij`. -/
theorem psd4_scalar (p00 p01 p02 p03 p11 p12 p13 p22 p23 p33 y0 y1 y2 y3 : ℝ) (h1 : 0 < p00)
    (h2 : 0 < p00 * p11 - p01 ^ 2)
    (h3 : 0 < p00 * (p11 * p22 - p12 ^ 2) - p01 * (p01 * p22 - p12 * p02) +
      p02 * (p01 * p12 - p11 * p02))
    (h4 : 0 ≤ p00 * (p11 * (p22 * p33 - p23 ^ 2) - p12 * (p12 * p33 - p23 * p13) +
        p13 * (p12 * p23 - p22 * p13)) -
      p01 * (p01 * (p22 * p33 - p23 ^ 2) - p12 * (p02 * p33 - p23 * p03) +
        p13 * (p02 * p23 - p22 * p03)) +
      p02 * (p01 * (p12 * p33 - p23 * p13) - p11 * (p02 * p33 - p23 * p03) +
        p13 * (p02 * p13 - p12 * p03)) -
      p03 * (p01 * (p12 * p23 - p22 * p13) - p11 * (p02 * p23 - p22 * p03) +
        p12 * (p02 * p13 - p12 * p03))) :
    0 ≤ p00 * y0 ^ 2 + p11 * y1 ^ 2 + p22 * y2 ^ 2 + p33 * y3 ^ 2 + 2 * p01 * y0 * y1 +
      2 * p02 * y0 * y2 + 2 * p03 * y0 * y3 + 2 * p12 * y1 * y2 + 2 * p13 * y1 * y3 + 2 * p23 * y2 * y3 := by
  have hq2 : 0 < (p00 * p11 - p01 ^ 2) * (p00 * p22 - p02 ^ 2) - (p00 * p12 - p01 * p02) ^ 2 := by
    rw [minor3_identity]
    exact mul_pos h1 h3
  have hQ1 := psd3 (p00 * p11 - p01 ^ 2) (p00 * p12 - p01 * p02) (p00 * p13 - p01 * p03)
    (p00 * p22 - p02 ^ 2) (p00 * p23 - p02 * p03) (p00 * p33 - p03 ^ 2) y1 y2 y3 h2 hq2
    (by rw [minor4_identity]; exact mul_nonneg (sq_nonneg p00) h4)
  refine nonneg_of_mul_nonneg_right ?_ h1
  rw [schur_step1]
  exact add_nonneg (sq_nonneg _) hQ1

theorem sylvester4_psd (p : Fin 4 → Fin 4 → ℝ) (hp : ∀ i j, p i j = p j i)
    (h1 : 0 < p 0 0) (h2 : 0 < p 0 0 * p 1 1 - p 0 1 ^ 2)
    (h3 : 0 < p 0 0 * (p 1 1 * p 2 2 - p 1 2 ^ 2) - p 0 1 * (p 0 1 * p 2 2 - p 1 2 * p 0 2) +
      p 0 2 * (p 0 1 * p 1 2 - p 1 1 * p 0 2))
    (h4 : 0 ≤ p 0 0 * (p 1 1 * (p 2 2 * p 3 3 - p 2 3 ^ 2) - p 1 2 * (p 1 2 * p 3 3 - p 2 3 * p 1 3) +
        p 1 3 * (p 1 2 * p 2 3 - p 2 2 * p 1 3)) -
      p 0 1 * (p 0 1 * (p 2 2 * p 3 3 - p 2 3 ^ 2) - p 1 2 * (p 0 2 * p 3 3 - p 2 3 * p 0 3) +
        p 1 3 * (p 0 2 * p 2 3 - p 2 2 * p 0 3)) +
      p 0 2 * (p 0 1 * (p 1 2 * p 3 3 - p 2 3 * p 1 3) - p 1 1 * (p 0 2 * p 3 3 - p 2 3 * p 0 3) +
        p 1 3 * (p 0 2 * p 1 3 - p 1 2 * p 0 3)) -
      p 0 3 * (p 0 1 * (p 1 2 * p 2 3 - p 2 2 * p 1 3) - p 1 1 * (p 0 2 * p 2 3 - p 2 2 * p 0 3) +
        p 1 2 * (p 0 2 * p 1 3 - p 1 2 * p 0 3)))
    (y : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, p i j * y i * y j := by
  have key := psd4_scalar (p 0 0) (p 0 1) (p 0 2) (p 0 3) (p 1 1) (p 1 2) (p 1 3) (p 2 2) (p 2 3) (p 3 3)
    (y 0) (y 1) (y 2) (y 3) h1 h2 h3 h4
  simp only [Fin.sum_univ_four]
  rw [hp 1 0, hp 2 0, hp 3 0, hp 2 1, hp 3 1, hp 3 2]
  linarith [key]

theorem quad_congr (p : Fin 4 → Fin 4 → ℝ) (e : Fin 4 → ℝ) (he : ∀ i, e i ≠ 0) (y : Fin 4 → ℝ) :
    ∑ i, ∑ j, p i j * y i * y j =
      ∑ i, ∑ j, (e i * e j * p i j) * (y i / e i) * (y j / e j) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show e i * e j * p i j * (y i / e i) * (y j / e j) =
      p i j * y i * y j * (e i / e i) * (e j / e j) by ring, div_self (he i), div_self (he j),
    mul_one, mul_one]

end Input2L4Sylvester604
