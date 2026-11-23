import MinimumTargetSixInputs
import ActualLocalC0

/-! The exact original minimum KW target with five supplied analytic inputs.
The original quantitative local C0 estimate is now supplied by its standalone
theorem, with the already-certified constant-principal Holder theorem retained. -/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetFiveInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly
open KWA3BranchGood KWA3ConditionalMinimumTarget

theorem conditional_minimum_kw_target_five_inputs (d : Data)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetSixInputs.conditional_minimum_kw_target_six_inputs d
    hcoercive hannihilator KWActualLocalC0.actual_classical_local_c0 hSch hsm hORD

end KWMinimumTargetFiveInputs
