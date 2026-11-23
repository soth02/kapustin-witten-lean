import Input1UnconditionalCoercivity
import Input2UnconditionalDomain
import Input3OrdinaryCalculusConsumer

set_option autoImplicit false
namespace KWThreeInputsUnconditional
open KWTargetApproximation KWMinimumTarget

/-- The original 103 conclusion, with all three research inputs supplied in Lean. -/
theorem minimum_target (d : Data) : MinimumKWTarget d :=
  Input3OrdinaryCalculusComplete.minimum_target_from_first_two d
    (Input1Unconditional.core_lower_bound d) (Input2Unconditional.static_zero_annihilator d)

end KWThreeInputsUnconditional
