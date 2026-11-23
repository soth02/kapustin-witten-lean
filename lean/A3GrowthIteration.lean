import A3GrowthCalculus
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace KWA3GrowthIteration

def nextWeight (a : ℝ) : ℝ := min (1/2) (2*a+1)
def weightAt (nu : ℝ) (n : ℕ) : ℝ := min (1/2) (-1+(2:ℝ)^n*nu)
def capIndex (nu : ℝ) : ℕ := ⌈(3/2 : ℝ)/nu⌉₊

theorem weight_zero (nu : ℝ) (hnu : nu ≤ 3/2) : weightAt nu 0 = -1+nu := by
  unfold weightAt
  norm_num only [pow_zero,one_mul]
  exact min_eq_right (by linarith)

theorem weight_succ (nu : ℝ) (n : ℕ) :
    weightAt nu (n+1) = nextWeight (weightAt nu n) := by
  unfold weightAt nextWeight
  rw [pow_succ]
  by_cases h : -1+(2:ℝ)^n*nu ≤ 1/2
  · rw [min_eq_right h]
    congr 1
    ring
  · have h' : 1/2 ≤ -1+(2:ℝ)^n*nu := le_of_not_ge h
    rw [min_eq_left h']
    rw [min_eq_left (by norm_num : (1/2 : ℝ) ≤ 2*(1/2)+1)]
    apply min_eq_left
    nlinarith

theorem weight_above_minus_one (nu : ℝ) (hnu : 0 < nu) (n : ℕ) :
    -1 < weightAt nu n := by
  unfold weightAt
  apply lt_min (by norm_num)
  have h : 0 < (2:ℝ)^n*nu := mul_pos (by positivity) hnu
  linarith

theorem weight_le_half (nu : ℝ) (n : ℕ) : weightAt nu n ≤ 1/2 := min_le_left _ _

theorem weight_monotone_step (a : ℝ) (ha : -1 < a) (hc : a ≤ 1/2) :
    a ≤ nextWeight a := by
  exact le_min hc (by linarith)

theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith

/-- An explicit finite (nonoptimal) stopping index. This certifies the
iteration arithmetic, not any use of a parametrix on an actual field. -/
theorem weight_at_capIndex (nu : ℝ) (hnu : 0 < nu) :
    weightAt nu (capIndex nu) = 1/2 := by
  have hn : (3/2 : ℝ)/nu ≤ (capIndex nu : ℝ) := Nat.le_ceil _
  have hp := nat_le_two_pow (capIndex nu)
  have hmul := (div_le_iff₀ hnu).mp (hn.trans hp)
  exact min_eq_left (by linarith)

/-- The same half-order cap works throughout the actual078 exponent range.
After applying the order-minus-one map, every retained source exponent is
at least nextWeight a. The cutoff term is explicitly included. -/
theorem source_weight_bounds (nu beta a : ℝ) (hnu : 0 < nu)
    (hgap : 3/2+nu < beta) (ha : -1 < a) :
    nextWeight a ≤ beta-1 ∧ nextWeight a ≤ 2*a+1 ∧
    nextWeight a ≤ a+beta ∧ nextWeight a ≤ a+1 := by
  have hc : nextWeight a ≤ 1/2 := min_le_left _ _
  have hq : nextWeight a ≤ 2*a+1 := min_le_right _ _
  refine ⟨by linarith,hq,by linarith,?_⟩
  by_cases h : a < 0
  · linarith
  · have h' : 0 ≤ a := le_of_not_gt h
    linarith

theorem iteration_window (nu beta : ℝ) (hnu : 0 < nu)
    (hb : beta < 2) (hgap : 3/2+nu < beta) (n : ℕ) :
    -1 < -1+nu/2 ∧ -1+nu/2 < weightAt nu n ∧ weightAt nu n < 1 := by
  have hpow : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hpow hnu.le
  refine ⟨by linarith,?_,lt_of_le_of_lt (weight_le_half nu n) (by norm_num)⟩
  unfold weightAt
  exact lt_min (by linarith) (by nlinarith)

end KWA3GrowthIteration
