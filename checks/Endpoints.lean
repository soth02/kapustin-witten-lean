import KWExistentialMinimum
import KWReferenceCurvatureGoal

open KWTargetApproximation KWMinimumTarget

example : ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d :=
  KWExistentialSource.exists_valid_scalar_minimum_kw_target

example : ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d :=
  KWReferenceCurvature.exists_valid_scalar_minimum_kw_target

#print axioms KWExistentialSource.exists_valid_scalar_minimum_kw_target
#print axioms KWReferenceCurvature.exists_valid_scalar_minimum_kw_target
