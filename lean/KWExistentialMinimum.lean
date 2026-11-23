import KWExistentialReference
import KWThreeInputsUnconditional

namespace KWExistentialSource
open KWTargetApproximation KWMinimumTarget KWDataExist212

/-- The original minimum target on one valid datum carrying the constructed scalar. -/
theorem exists_valid_scalar_minimum_kw_target :
    ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d := by
  obtain ⟨u, hu, _⟩ := reference
  exact ⟨withScalar u, withScalar_valid u, hu, KWThreeInputsUnconditional.minimum_target _⟩

end KWExistentialSource
