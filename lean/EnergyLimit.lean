import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Topology

namespace Input2EnergyLimit581

theorem energy_bound_tendsto_zero (K C : ℝ) :
    Tendsto (fun j : ℕ => K * (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
      (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)))) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := ((h.const_mul 2).add ((h.pow 2).const_mul (Real.log 2))).const_mul
    (K * 6 * Real.pi * C ^ 2)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
  convert hp using 1
  funext j
  have hj : (j : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  <;> ring

end Input2EnergyLimit581
