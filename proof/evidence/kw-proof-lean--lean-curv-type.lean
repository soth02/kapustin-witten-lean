import Lean
import KWReferenceCurvatureGoal
import KWScalarReviewGoal
import KWPhysicalErrorBound

open Lean Elab Command
open KWTargetApproximation KWMinimumTarget KWReferenceCurvature

example (d : Data) (hd : ValidData d) (hs : ScalarData d) : SolutionError d :=
  KWNonlinearStability.solution_error d hd hs

run_cmd do
  let env ← getEnv
  let some original := env.find? `KWScalarReview.exists_valid_scalar_minimum_kw_target | throwError "original absent"
  let some curv := env.find? `KWReferenceCurvature.exists_valid_scalar_minimum_kw_target | throwError "integration absent"
  unless original.type == curv.type do throwError "stored original and curvature existential types differ"
  logInfo "Stored Rule-68 goal type identical. Full physical error assertion accepted by direct type conversion."

