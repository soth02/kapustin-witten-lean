import RadialDefinitions718
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1HomogeneousLift062

/-- Positive-scaling homogeneity of degree `-lambda` of the radial lift
`x ↦ ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)` (real power), for every `G` and every `x`,
including `x = 0` (both sides then reduce by `‖0‖ = 0` and `0⁻¹ = 0`).
Planner unit input1/062/T6H-HOMOG062; 940 PROOF.md:28. Telescope unchanged
from the frozen STATEMENT.lean. -/
theorem lift_scaling (lambda : ℝ) (G : Space → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    ‖c • x‖ ^ (-lambda) • G (‖c • x‖⁻¹ • (c • x)) =
      c ^ (-lambda) • (‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)) := by
  -- (1) ‖c • x‖ = c * ‖x‖
  have hn : ‖c • x‖ = c * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  -- (3) the direction is scale invariant (also at x = 0)
  have hdir : (c * ‖x‖)⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), mul_one]
  -- (2) multiplicativity of the real power for nonnegative bases; (4) mul_smul
  rw [hn, hdir, Real.mul_rpow hc.le (norm_nonneg x), mul_smul]

/-- Control (i), independent of `lift_scaling`: at `c = 1` both sides agree. -/
theorem control_c_one (lambda : ℝ) (G : Space → V) (x : Space) :
    ‖(1 : ℝ) • x‖ ^ (-lambda) • G (‖(1 : ℝ) • x‖⁻¹ • ((1 : ℝ) • x)) =
      (1 : ℝ) ^ (-lambda) • (‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)) := by
  simp only [one_smul, Real.one_rpow]

/-- Control (ii), discrimination instance: `lambda = 1`, constant `G = fibreWitness`,
`x = northVec`, `c = 2`. -/
theorem control_instance :
    ‖(2 : ℝ) • northVec‖ ^ (-(1 : ℝ)) • fibreWitness =
      (2 : ℝ) ^ (-(1 : ℝ)) • ((1 : ℝ) • fibreWitness) := by
  have h := lift_scaling 1 (fun _ => fibreWitness) 2 two_pos northVec
  simpa only [northVec_norm, Real.one_rpow] using h

/-- The sign mutant (`c ^ lambda` in place of `c ^ (-lambda)`) is false at the
discrimination instance, refuted through `fibreWitness_ne`. -/
theorem control_sign_mutant_refuted :
    ¬ (‖(2 : ℝ) • northVec‖ ^ (-(1 : ℝ)) • fibreWitness =
        (2 : ℝ) ^ (1 : ℝ) • ((1 : ℝ) • fibreWitness)) := by
  intro h
  have hn : ‖(2 : ℝ) • northVec‖ = 2 := by
    rw [norm_smul, northVec_norm, Real.norm_eq_abs, abs_of_pos two_pos, mul_one]
  rw [hn, Real.rpow_neg_one, Real.rpow_one, one_smul] at h
  have h0 : ((2 : ℝ)⁻¹ - 2) • fibreWitness = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h0 with h1 | h1
  · norm_num at h1
  · exact fibreWitness_ne h1

/-- The universal sign-mutant family is refuted (kernel example). -/
theorem control_sign_mutant_universal_refuted :
    ¬ (∀ (lambda : ℝ) (G : Space → V) (c : ℝ), 0 < c → ∀ x : Space,
        ‖c • x‖ ^ (-lambda) • G (‖c • x‖⁻¹ • (c • x)) =
          c ^ lambda • (‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x))) := by
  intro hall
  have h := hall 1 (fun _ => fibreWitness) 2 two_pos northVec
  simp only [northVec_norm, Real.one_rpow] at h
  exact control_sign_mutant_refuted h

end Input1HomogeneousLift062
