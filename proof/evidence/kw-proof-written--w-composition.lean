import Joint686FourPremise
import MinimumTargetThreeInputs

noncomputable section
set_option autoImplicit false
namespace MinimumKWActualDatum947
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3InverseInterface KWA3OrdinaryCalculusImport
open KWA3CoreCoerciveUniqueness KWA3MinimumTargetAssembly KWA3BranchGood
open KWA3ConditionalMinimumTarget KWActualInteriorSmoothing

/-- One datum from accepted686 (`scalarData_of_four_smooth`), with its two
guards kept as conjuncts, carries `MinimumKWTarget` by accepted103
(`conditional_minimum_kw_target_three_inputs`) applied at that SAME datum. -/
theorem exists_guarded_minimum_kw_target
    (h1 : KWE1Bdd300.E1BddSmooth)
    (ha : KWEHead511.E2a480)
    (hb : KWEHead511.E2b480)
    (hc : KWEHead511.E2c480)
    (hcoercive : ∀ d : Data, ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ CoreLowerBound d hs.1 0 C0)
    (hannihilator : ∀ d : Data, ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, OrdinaryCalculus nu) :
    ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d := by
  obtain ⟨d, hd, hs⟩ := KWJoint681.scalarData_of_four_smooth h1 ha hb hc
  exact ⟨d, hd, hs,
    KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs d
      (hcoercive d) (hannihilator d) hORD⟩

end MinimumKWActualDatum947
