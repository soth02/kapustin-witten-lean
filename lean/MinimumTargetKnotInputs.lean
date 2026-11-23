import MinimumTargetReducedInputs
import ScalarUpgradePackage

/-! Same minimum KW target and eight input slots. The scalar-upgrade slot
is narrowed to the still-unproved knot estimate. The ordinary clauses now
follow from the scalar data and the Schauder supplier already on the list. -/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetKnotInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWTargetKnotRates KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3QuantitativeLocalC0 KWA3LinearHolder KWA3CoreCoerciveUniqueness
open KWA3MinimumTargetAssembly KWA3BranchGood KWScalarUpgradePackage
open KWA3ConditionalMinimumTarget

theorem conditional_minimum_kw_target_knot_inputs (d : Data)
    (hknots : ValidData d → ScalarData d → KnotsEstimate d)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d := by
  apply KWMinimumTargetReducedInputs.conditional_minimum_kw_target_eight_inputs d
    (fun hd hs=>packaged_scalar_seven_fourths d hs hSch (hknots hd hs))
    hcoercive hannihilator hC0 hlinear hSch hsm hORD

end KWMinimumTargetKnotInputs
