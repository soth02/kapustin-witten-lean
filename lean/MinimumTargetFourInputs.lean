import MinimumTargetFiveInputs
import ActualScalarSchauder

/-! The unchanged original minimum KW target with four supplied analytic inputs.
The original scalar Schauder estimate is supplied by a standalone theorem.
The remaining hypotheses are actual static core coercivity, separate zero
annihilator, small interior smoothing, and the specialized ordinary calculus.
ScalarData, and hence the straight scalar background, is still supplied.
This theorem does not prove any of those four suppliers for the actual problem.
-/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetFourInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly
open KWA3BranchGood KWA3ConditionalMinimumTarget

theorem conditional_minimum_kw_target_four_inputs (d : Data)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetFiveInputs.conditional_minimum_kw_target_five_inputs d
    hcoercive hannihilator KWActualScalarSchauder.actual_classical_scalar_schauder hsm hORD

end KWMinimumTargetFourInputs
