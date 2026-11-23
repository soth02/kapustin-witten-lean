import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite nonnegative-weight moments and the associated polynomial determinant.
No integral, physical derivative, scalar residual, or PDE comparison is asserted.
The pairFr/pairFs/pairFrs definitions below are polynomial formulas only;
this file does not identify them with Lean's derivative operator.
-/

noncomputable section
open scoped BigOperators

namespace KWMomentVariance

def moment0 {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ s, w i
def moment1 {ι : Type*} (s : Finset ι) (w t : ι → ℝ) : ℝ := ∑ i ∈ s, w i * t i
def moment2 {ι : Type*} (s : Finset ι) (w t : ι → ℝ) : ℝ := ∑ i ∈ s, w i * (t i)^2

/-- Finite weighted variance; weights may vanish and the finset may be empty. -/
theorem finite_moment_variance {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ moment0 s w * moment2 s w t - (moment1 s w t)^2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => w i * t i) (f := w) (g := fun i => w i * (t i)^2)
    hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg (t i)))
    (fun i _ => by ring)
  unfold moment0 moment1 moment2
  linarith

def pairF (r s y a b c : ℝ) : ℝ := y * (r*s*a + (r+s)*y*b + y^2*c)
def pairFr (s y a b : ℝ) : ℝ := y * (s*a + y*b)
def pairFs (r y a b : ℝ) : ℝ := y * (r*a + y*b)
def pairFrs (y a : ℝ) : ℝ := y*a

/-- A real polynomial identity, independent of any sign assumptions. -/
theorem pair_determinant_identity (r s y a b c : ℝ) :
    pairF r s y a b c * pairFrs y a - pairFr s y a b * pairFs r y a b =
      y^4 * (a*c-b^2) := by
  unfold pairF pairFrs pairFr pairFs
  ring

/-- Conditional polynomial sign; the moment inequality is an explicit hypothesis. -/
theorem pair_determinant_nonnegative (r s y a b c : ℝ) (hm : 0 ≤ a*c-b^2) :
    0 ≤ pairF r s y a b c * pairFrs y a - pairFr s y a b * pairFs r y a b := by
  rw [pair_determinant_identity]
  exact mul_nonneg (by positivity) hm

/-- The sign instantiated with actual finite nonnegative-weight moments. -/
theorem finite_moment_pair_nonnegative {ι : Type*}
    (indices : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ indices, 0 ≤ w i)
    (r s y : ℝ) :
    0 ≤ pairF r s y (moment0 indices w) (moment1 indices w t) (moment2 indices w t) *
          pairFrs y (moment0 indices w) -
        pairFr s y (moment0 indices w) (moment1 indices w t) *
          pairFs r y (moment0 indices w) (moment1 indices w t) := by
  exact pair_determinant_nonnegative r s y _ _ _ (finite_moment_variance indices w t hw)

#print axioms finite_moment_variance
#print axioms pair_determinant_identity
#print axioms pair_determinant_nonnegative
#print axioms finite_moment_pair_nonnegative

end KWMomentVariance
