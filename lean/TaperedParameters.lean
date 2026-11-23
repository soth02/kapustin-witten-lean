import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A concrete parameter choice for every positive scalar coefficient
lower bound. The parameters are chosen before any collar center. -/
namespace KWTaperedParameters

/-- A rational collar width suffices: c<=1 gives c^2<=c, avoiding any
extra square-root premise. No upper bound on m is required. -/
theorem parameters_exist (m : ℝ) (hm : 0 < m) :
    ∃ beta c : ℝ, 1 < beta ∧ beta < 2 ∧ 0 < c ∧ c ≤ 1 ∧
      beta*(beta-1)+beta*(beta+2)*c^2 ≤ m := by
  let delta : ℝ := min (1/2) (m/4)
  let beta : ℝ := 1+delta
  have hd : 0 < delta := lt_min (by norm_num) (by positivity)
  have hdhalf : delta ≤ 1/2 := min_le_left _ _
  have hdm : delta ≤ m/4 := min_le_right _ _
  have hb1 : 1 < beta := by dsimp [beta]; linarith
  have hb2 : beta < 2 := by dsimp [beta]; linarith
  have hfirst : beta*(beta-1) ≤ m/2 := by
    have he : beta-1=delta := by dsimp [beta]; ring
    rw [he]
    nlinarith
  have hB : 0 < beta*(beta+2) := by positivity
  let c : ℝ := min 1 (m/(2*(beta*(beta+2))))
  have hc : 0 < c := lt_min zero_lt_one (div_pos hm (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcBudget : c ≤ m/(2*(beta*(beta+2))) := min_le_right _ _
  have hcSquare : c^2 ≤ c := by nlinarith
  have hsecond : beta*(beta+2)*c^2 ≤ m/2 := by
    have hlinear := (le_div_iff₀ (by positivity : 0 < 2*(beta*(beta+2)))).mp hcBudget
    have hquad := mul_le_mul_of_nonneg_left hcSquare hB.le
    apply hquad.trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    convert hlinear using 1
    ring
  refine ⟨beta,c,hb1,hb2,hc,hc1,?_⟩
  calc
    _ ≤ m/2+m/2 := add_le_add hfirst hsecond
    _ = m := by ring

end KWTaperedParameters
