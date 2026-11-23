import MinimumTargetFourInputs
import ActualInteriorSmoothing

/-! The unchanged minimum KW target now has three supplied analytic inputs.
The actual weak-field smoothing application is proved by an all-orders
induction. Static core coercivity, separate zero annihilator and ordinary
calculus remain explicit hypotheses; the scalar background is supplied.
This theorem does not prove those three suppliers for the actual operator. -/
noncomputable section
set_option autoImplicit false
namespace KWMinimumTargetThreeInputs
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly KWA3BranchGood
open KWA3ConditionalMinimumTarget KWActualInteriorSmoothing

theorem conditional_minimum_kw_target_three_inputs (d : Data)
    (hcoercive : ∀_hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀_hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d := by
  apply KWMinimumTargetFourInputs.conditional_minimum_kw_target_four_inputs d
    hcoercive hannihilator _ hORD
  intro hd hs nu hn _hquarter
  exact actual_small_interior_smoothing d hd hs nu hn.le

end KWMinimumTargetThreeInputs
