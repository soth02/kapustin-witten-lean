import CPhysData
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace CPhysInverseContinuity059

-- These instances retain the ordinary finite-product matrix topology.
attribute [local instance] Matrix.linftyOpSemiNormedRing
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem Uinv_eq_exp_neg (α : ℝ) :
    KWCPhys363.Uinv α = NormedSpace.exp ℝ (-(α • KWCPhys363.G)) := by
  unfold KWCPhys363.Uinv KWCPhys363.U
  rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_exp]

/-- Continuity on every real angle of the unchanged physical inverse frame. -/
theorem Uinv_continuous : Continuous KWCPhys363.Uinv := by
  have h : Continuous (fun α : ℝ => NormedSpace.exp ℝ (-(α • KWCPhys363.G))) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
  simpa only [← Uinv_eq_exp_neg] using h

end CPhysInverseContinuity059
