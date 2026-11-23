/-
Packet 102, lane B -- the uniform `p`-weighted bound for the frozen normalized
scalar family `KWRFamily102.RFamily102`.

Pure scalar work: no table, no `Fin 24`, no `Rtab097N`.  For `0 < ρ < h < 1`,
`0 < s` and `h^2 + s^2 = 1`, every member `x` of the family satisfies

    (1 - h^2) * |x| ≤ 4 + 2/ρ^2.

The weight `1 - h^2` equals `s^2`, so every alternative collapses to
`a + b * (1/h^2)` with `a ≤ 4` and `0 ≤ b ≤ 2`, and `1/h^2 ≤ 1/ρ^2`.
-/
import RFamilyData102

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRBound102

open KWRFamily102

/-- **Lane B export.**  Uniform weighted bound on the frozen family, with the
exact quantifier order the parent's `r_weighted_bound102` needs. -/
theorem family_weighted_bound102 {ρ h s x : ℝ}
    (hr0 : 0 < ρ) (hrh : ρ < h) (hh1 : h < 1) (hs0 : 0 < s)
    (hps : h ^ 2 + s ^ 2 = 1) (hx : RFamily102 h s x) :
    (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2 := by
  have hh0 : 0 < h := lt_trans hr0 hrh
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg h]
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hs1 : s ≤ 1 := by nlinarith
  have hhle : h ≤ 1 := le_of_lt hh1
  have hs3 : s ^ 3 ≤ 1 := by nlinarith
  have hs4 : s ^ 4 ≤ 1 := by nlinarith
  have hs3n : (0:ℝ) ≤ s ^ 3 := by positivity
  have hs4n : (0:ℝ) ≤ s ^ 4 := by positivity
  have hps' : (1:ℝ) - h ^ 2 = s ^ 2 := by linarith
  have hrho2 : (0:ℝ) < ρ ^ 2 := by positivity
  have hq : 1 / h ^ 2 ≤ 1 / ρ ^ 2 := by
    refine one_div_le_one_div_of_le hrho2 ?_
    nlinarith
  have hqinv : (0:ℝ) ≤ 2 / ρ ^ 2 := by positivity
  -- master reduction: `a + b * (1/h^2) ≤ 4 + 2/ρ^2` for `a ≤ 4`, `0 ≤ b ≤ 2`.
  have hmaster : ∀ a b : ℝ, a ≤ 4 → 0 ≤ b → b ≤ 2 → a + b * (1 / h ^ 2) ≤ 4 + 2 / ρ ^ 2 := by
    intro a b ha hb0 hb2
    have hinv : (0:ℝ) ≤ 1 / h ^ 2 := by positivity
    have h1 : b * (1 / h ^ 2) ≤ 2 * (1 / h ^ 2) := mul_le_mul_of_nonneg_right hb2 hinv
    have h2 : (2:ℝ) * (1 / h ^ 2) ≤ 2 * (1 / ρ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hq (by norm_num)
    have h3 : (2:ℝ) * (1 / ρ ^ 2) = 2 / ρ ^ 2 := by ring
    linarith
  rw [hps']
  rcases hx with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [h0]; simp only [abs_zero, mul_zero]; linarith
  · rw [h1, abs_of_nonneg (by positivity)]
    have e : s ^ 2 * (1 / s ^ 2 + 2 * s ^ 2 / h ^ 2) = 1 + (2 * s ^ 4) * (1 / h ^ 2) := by
      field_simp; ring
    rw [e]; exact hmaster 1 (2 * s ^ 4) (by norm_num) (by linarith) (by linarith)
  · rw [h2, abs_of_nonneg (by positivity)]
    have e : s ^ 2 * (2 + 1 / s ^ 2 + 2 / h ^ 2)
        = (2 * s ^ 2 + 1) + (2 * s ^ 2) * (1 / h ^ 2) := by field_simp; ring
    rw [e]; exact hmaster (2 * s ^ 2 + 1) (2 * s ^ 2) (by linarith) (by positivity) (by linarith)
  · rw [h3, abs_of_nonneg (by positivity)]
    have e : s ^ 2 * (2 * s ^ 2 / h ^ 2) = 0 + (2 * s ^ 4) * (1 / h ^ 2) := by
      field_simp; ring
    rw [e]; exact hmaster 0 (2 * s ^ 4) (by norm_num) (by linarith) (by linarith)
  · rw [h4, abs_of_nonneg (by positivity)]
    have e : s ^ 2 * (2 + 2 / h ^ 2) = (2 * s ^ 2) + (2 * s ^ 2) * (1 / h ^ 2) := by
      field_simp; ring
    rw [e]; exact hmaster (2 * s ^ 2) (2 * s ^ 2) (by linarith) (by positivity) (by linarith)
  · rw [h5]
    have : s ^ 2 * (4 * h ^ 2) ≤ 4 := by nlinarith
    linarith
  · rw [h6]
    have : s ^ 2 * (4 * h * s) ≤ 4 := by nlinarith [pow_pos hs0 3, mul_nonneg hs3n hh0.le]
    linarith
  · rw [h7]
    have e : s ^ 2 * (2 * s * (1 + 1 / h ^ 2)) = (2 * s ^ 3) + (2 * s ^ 3) * (1 / h ^ 2) := by
      field_simp; ring
    rw [e]; exact hmaster (2 * s ^ 3) (2 * s ^ 3) (by linarith) (by linarith) (by linarith)
  · rw [h8]
    have hp1 : (0:ℝ) ≤ 4 * s ^ 2 := by positivity
    have hp2 : (0:ℝ) ≤ 2 / h ^ 2 := by positivity
    have habs : |4 * s ^ 2 - 2 / h ^ 2| ≤ 4 * s ^ 2 + 2 / h ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hstep : s ^ 2 * |4 * s ^ 2 - 2 / h ^ 2| ≤ s ^ 2 * (4 * s ^ 2 + 2 / h ^ 2) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have e : s ^ 2 * (4 * s ^ 2 + 2 / h ^ 2) = (4 * s ^ 4) + (2 * s ^ 2) * (1 / h ^ 2) := by
      field_simp; ring
    refine le_trans hstep ?_
    rw [e]; exact hmaster (4 * s ^ 4) (2 * s ^ 2) (by linarith) (by positivity) (by linarith)
  · rw [h9]
    have : s ^ 2 * 2 ≤ 2 := by nlinarith
    linarith
  · rw [h10]
    have : s ^ 2 * (2 * h) ≤ 2 := by nlinarith
    linarith
  · rw [h11]
    have e : s ^ 2 * (2 * s ^ 2 / h ^ 2) = 0 + (2 * s ^ 4) * (1 / h ^ 2) := by
      field_simp; ring
    rw [e]; exact hmaster 0 (2 * s ^ 4) (by norm_num) (by linarith) (by linarith)

end KWRBound102
