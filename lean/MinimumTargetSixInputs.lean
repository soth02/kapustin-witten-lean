import MinimumTargetScalarInputs
import ActualLinearHolder

/-! The exact original minimum KW target with six supplied analytic inputs.
The fixed local linear Holder theorem is proved, not supplied as an input. -/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetSixInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3QuantitativeLocalC0 KWA3CoreCoerciveUniqueness
open KWA3MinimumTargetAssembly KWA3BranchGood KWA3ConditionalMinimumTarget

theorem conditional_minimum_kw_target_six_inputs (d : Data)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hC0 : ClassicalLocalC0)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetScalarInputs.conditional_minimum_kw_target_seven_inputs d
    hcoercive hannihilator hC0 KWActualLinearHolder.actual_classical_linear_holder hSch hsm hORD

end KWMinimumTargetSixInputs
