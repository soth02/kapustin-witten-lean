import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Input2B4ShiftEntries601

theorem radicand_pos (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - b ^ 2 := by
  nlinarith [hb.1, hb.2]

theorem rho_pos (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (1 - b ^ 2) := by
  exact Real.sqrt_pos.mpr (radicand_pos b hb)

theorem rho_sq (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := by
  exact Real.sq_sqrt (le_of_lt (radicand_pos b hb))

theorem rho_continuous : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))

theorem rho_hasDerivAt (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-(b / Real.sqrt (1 - b ^ 2))) b := by
  convert (HasDerivAt.const_sub 1 ((hasDerivAt_id b).pow 2)).sqrt
    (ne_of_gt (radicand_pos b hb)) using 1 <;> simp only [id_eq]
  <;> field_simp <;> ring

theorem qa_hasDerivAt (k : ℤ) (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) * ((k : ℝ) + 1 / 2))
      (-(b / Real.sqrt (1 - b ^ 2) * ((k : ℝ) + 1 / 2))) b := by
  convert (rho_hasDerivAt b hb).mul_const ((k : ℝ) + 1 / 2) using 1 <;> ring

theorem qd_hasDerivAt (k : ℤ) (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) * ((k : ℝ) - 1 / 2))
      (-(b / Real.sqrt (1 - b ^ 2) * ((k : ℝ) - 1 / 2))) b := by
  convert (rho_hasDerivAt b hb).mul_const ((k : ℝ) - 1 / 2) using 1 <;> ring

theorem qq_derivative_value (b r : ℝ) (hr : r ≠ 0) :
    -(b / r) * (-(Real.sqrt 2 * r)) + r * (-(Real.sqrt 2 * (-(b / r)))) =
      2 * Real.sqrt 2 * b := by
  field_simp
  <;> ring

theorem qq_hasDerivAt (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) * (-(Real.sqrt 2 * Real.sqrt (1 - t ^ 2))))
      (2 * Real.sqrt 2 * b) b := by
  convert (rho_hasDerivAt b hb).mul
    (HasDerivAt.neg (HasDerivAt.const_mul (Real.sqrt 2) (rho_hasDerivAt b hb))) using 1
  exact (qq_derivative_value b _ (ne_of_gt (rho_pos b hb))).symm

theorem beta_continuousOn :
    ContinuousOn (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
  exact continuousOn_id.div rho_continuous.continuousOn
    (fun t ht => ne_of_gt (rho_pos t ht))

theorem rho_div_continuousOn :
    ContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2) / t) (Set.Ioo (0 : ℝ) 1) := by
  exact rho_continuous.continuousOn.div continuousOn_id
    (fun t ht => ne_of_gt ht.1)

end Input2B4ShiftEntries601
