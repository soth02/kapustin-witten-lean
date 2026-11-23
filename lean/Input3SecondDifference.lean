import Input3SecondHigh
import Input3SecondLow

open scoped BigOperators
open Input3SeparatedKernel Input3UniformModes GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3SecondDifference

/-- All five corrected rows, including the zero mode and the actual equal-height branch. -/
theorem matrix_envelope (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → ∀ n : Lattice,
      N ((diff j)^[2] (coeff i y s) n) ≤
        C * (weight n)⁻¹ * Real.exp (-(|y-s| * lam n)/4) := by
  obtain ⟨A,hA,hi⟩ := high c hc hc2
  obtain ⟨B,hB,lo⟩ := low c hc hc2
  refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro i j y s hy hy' hs hs' n
  by_cases h : ∃ l, 12 < |(n l : ℝ)|
  · exact (hi i j y s hy hy' hs hs' n h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (weight_pos n).le))
      (Real.exp_pos _).le)
  · push_neg at h
    exact (lo i j y s hy hy' hs hs' n h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (weight_pos n).le))
      (Real.exp_pos _).le)

theorem radius_lower (n : Lattice) : (Real.pi/12)*(∑ l : Fin 3, |(n l : ℝ)|) ≤ lam n := by
  by_cases hn : n = 0
  · simp [hn,lam,xi]
  · have h := Input3HRGuard.weight_le_lam244 n hn
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos] at h
    nlinarith [Real.pi_pos]

/-- The exponential has the explicit positive rate π/48 in the integer ℓ¹ radius. -/
theorem l1_envelope (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → ∀ n : Lattice,
      N ((diff j)^[2] (coeff i y s) n) ≤ C * (weight n)⁻¹ *
        Real.exp (-(Real.pi/48) * |y-s| * ∑ l : Fin 3, |(n l : ℝ)|) := by
  obtain ⟨C,hC,h⟩ := matrix_envelope c hc hc2
  refine ⟨C,hC,?_⟩
  intro i j y s hy hy' hs hs' n
  refine (h i j y s hy hy' hs hs' n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (mul_nonneg hC.le (inv_nonneg.mpr (weight_pos n).le)))
  nlinarith only [mul_le_mul_of_nonneg_left (radius_lower n) (abs_nonneg (y-s))]

end Input3SecondDifference
