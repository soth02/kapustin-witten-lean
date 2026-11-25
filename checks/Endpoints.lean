import KWExistentialMinimum
import KWTwoStrandReference

open KWTargetApproximation KWMinimumTarget

example : ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d :=
  KWExistentialSource.exists_valid_scalar_minimum_kw_target

example : ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d :=
  KWReferenceCurvature.exists_valid_scalar_minimum_kw_target

#print axioms KWExistentialSource.exists_valid_scalar_minimum_kw_target
#print axioms KWReferenceCurvature.exists_valid_scalar_minimum_kw_target
#print axioms KWReferenceCurvature.reference_with_error
#print axioms KWTwoStrandReference.reference_minimum
#print axioms KWTwoStrandReference.one_strand_reference
#print axioms KWTwoStrandReference.genuinely_bent
