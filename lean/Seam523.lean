import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
set_option autoImplicit false
namespace KWGT231MinA
noncomputable def d2 (v : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => v (Function.update x i t)) s) (x i)
noncomputable def claplace (v : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, d2 v i x
noncomputable def HalfBall (R : ℝ) : Set (Fin 3 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 ∧ 0 < x 2}
def HalfBallMinPrinciple : Prop :=
  ∀ (R : ℝ) (v : (Fin 3 → ℝ) → ℝ), 0 < R →
    ContinuousOn v (closure (HalfBall R)) →
    ContDiffOn ℝ 2 v (HalfBall R) →
    (∀ x ∈ HalfBall R, claplace v x ≤ 0) →
    (∀ x ∈ frontier (HalfBall R), 0 ≤ v x) →
    ∀ x ∈ HalfBall R, 0 ≤ v x

end KWGT231MinA
