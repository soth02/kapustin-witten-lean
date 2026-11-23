/-
Packet 099, helper lane B.

Generic finite-matrix Schur test.  No symmetry, no positive-definiteness, no
operator norm, no Hilbert/Pi-norm substitution: `M` is an arbitrary real matrix
indexed by an arbitrary finite type, `C` bounds every absolute row sum AND every
absolute column sum, and the conclusion is stated against the explicit Euclidean
sum of squares `∑ i, (z i)^2`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace KWSchur099

open Finset

/-- Scalar AM-GM in the form used by the Schur test. -/
theorem two_mul_abs_le (x y : ℝ) : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
  have h := two_mul_le_add_sq |x| |y|
  rw [abs_mul]
  rw [sq_abs, sq_abs] at h
  linarith

/-- Schur test for a finite real matrix: if every absolute row sum and every
absolute column sum is at most `C`, then the quadratic form of `M` is bounded by
`C` times the Euclidean sum of squares. -/
theorem quad_abs_le {m : Type*} [Fintype m] [DecidableEq m]
    (M : m → m → ℝ) (C : ℝ) (z : m → ℝ)
    (hrow : ∀ i, ∑ j, |M i j| ≤ C)
    (hcol : ∀ j, ∑ i, |M i j| ≤ C) :
    |∑ i, ∑ j, z i * M i j * z j| ≤ C * ∑ i, (z i) ^ 2 := by
  -- Row bound: ∑ i ∑ j |M i j| * (z i)^2 ≤ C * ∑ z^2.
  have hA : (∑ i, ∑ j, |M i j| * (z i) ^ 2) ≤ C * ∑ i, (z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  -- Column bound: ∑ i ∑ j |M i j| * (z j)^2 ≤ C * ∑ z^2.
  have hB : (∑ i, ∑ j, |M i j| * (z j) ^ 2) ≤ C * ∑ i, (z i) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  calc |∑ i, ∑ j, z i * M i j * z j|
      ≤ ∑ i, |∑ j, z i * M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |M i j| * (|z i| * |z j|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        have : |z i * M i j * z j| = |M i j| * (|z i| * |z j|) := by
          rw [abs_mul, abs_mul]; ring
        exact this.le
    _ ≤ ∑ i, ∑ j, (|M i j| * (z i) ^ 2 / 2 + |M i j| * (z j) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h := two_mul_abs_le (z i) (z j)
        rw [abs_mul] at h
        have h2 := mul_le_mul_of_nonneg_left h (abs_nonneg (M i j))
        nlinarith [abs_nonneg (M i j), abs_nonneg (z i), abs_nonneg (z j)]
    _ = (∑ i, ∑ j, |M i j| * (z i) ^ 2) / 2 + (∑ i, ∑ j, |M i j| * (z j) ^ 2) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ C * ∑ i, (z i) ^ 2 := by linarith

end KWSchur099
