import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Input2LogCutoffFlat578

theorem scalar_lower (J s : ℝ) (hJ : 0 < J) (hs : 0 ≤ s)
    (h : s < Real.exp (-(4 * J))) :
    Real.smoothTransition ((Real.log s + 4 * J) / (2 * J)) *
      Real.smoothTransition (2 * Real.exp (4 * J) * s - 1) = 0 := by
  by_cases hz : s = 0
  · simp [hz, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  · have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hl := Real.log_lt_log hp h
    rw [Real.log_exp] at hl
    have ha : (Real.log s + 4 * J) / (2 * J) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos ha, zero_mul]

theorem scalar_upper (J s : ℝ) (hJ : 0 < J)
    (h : Real.exp (-(2 * J)) < s) :
    Real.smoothTransition ((Real.log s + 4 * J) / (2 * J)) *
      Real.smoothTransition (2 * Real.exp (4 * J) * s - 1) = 1 := by
  have hl := Real.log_lt_log (Real.exp_pos (-(2 * J))) h
  rw [Real.log_exp] at hl
  have ha : 1 ≤ (Real.log s + 4 * J) / (2 * J) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * J)).2
    linarith
  have he : Real.exp (-(4 * J)) ≤ Real.exp (-(2 * J)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt he h) (Real.exp_pos (4 * J))
  have hid : Real.exp (4 * J) * Real.exp (-(4 * J)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hid] at hm
  have hb : 1 ≤ 2 * Real.exp (4 * J) * s - 1 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb, one_mul]

theorem radius_continuous :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) := by
  exact ((EuclideanSpace.proj 0).continuous.pow 2).add
    ((EuclideanSpace.proj 1).continuous.pow 2)

end Input2LogCutoffFlat578
