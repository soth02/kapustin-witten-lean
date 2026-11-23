import Input3OrdinaryCalculusComplete
import MinimumTargetThreeInputs

noncomputable section
set_option autoImplicit false
namespace Input3OrdinaryCalculusComplete
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly KWA3BranchGood
open KWA3ConditionalMinimumTarget

/-- Direct application at the existing minimum-target theorem. Its first two
analytic inputs retain their original types. Input 3 is discharged. -/
theorem minimum_target_from_first_two (d : Data)
    (hcoercive : ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d, StaticZeroAnnihilator d hs.1) :
    MinimumKWTarget d :=
  KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs d hcoercive hannihilator ordinary_calculus

end Input3OrdinaryCalculusComplete
