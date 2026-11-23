import MinimumTargetKnotInputs
import KnotJetAssembly

/-! The exact minimum target with seven analytic supplier slots. The
entire scalar estimate package follows from ScalarData and the existing
Schauder input; no independent knot or ordinary scalar estimate remains. -/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetScalarInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3QuantitativeLocalC0 KWA3LinearHolder KWA3CoreCoerciveUniqueness
open KWA3MinimumTargetAssembly KWA3BranchGood KWA3ConditionalMinimumTarget

theorem conditional_minimum_kw_target_seven_inputs (d : Data)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWMinimumTargetKnotInputs.conditional_minimum_kw_target_knot_inputs d
    (fun hd hs=>KWKnotJetAssembly.actual_knots_estimate d hd.1 hs hSch)
    hcoercive hannihilator hC0 hlinear hSch hsm hORD

end KWMinimumTargetScalarInputs
