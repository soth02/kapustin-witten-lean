import A3ConditionalMinimumTarget
import ScalarGradientDischarge

/-! The original target with one redundant analytic supplier removed.
Scalar Schauder remains explicit; this file does not certify that import.
The reduction preserves all quantifiers, boundary filters and competitors. -/
set_option autoImplicit false
noncomputable section
namespace KWMinimumTargetReducedInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3QuantitativeLocalC0 KWA3LinearHolder KWA3ConditionalMinimumTarget
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly KWA3BranchGood

theorem conditional_minimum_kw_target_eight_inputs (d : Data)
    (hSC : ValidData d → ScalarData d → KWPackagedScalarImport.I0 d (7/4))
    (hcoercive : ∀hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d (hSC hd hs).base.smooth 0 C0)
    (hannihilator : ∀hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d (hSC hd hs).base.smooth)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d := by
  apply conditional_minimum_kw_target d hSC
    (fun _ hs=>KWScalarGradientDischarge.scaledScalarGradient_of_schauder
      d hs.1 hs.2.1 hs.2.2.1 hSch)
    hcoercive hannihilator hC0 hlinear hSch hsm hORD

end KWMinimumTargetReducedInputs
