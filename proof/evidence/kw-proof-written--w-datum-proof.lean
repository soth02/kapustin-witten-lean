import Consumer300
import KWScalarSchauderFiniteInduction102
import E2cRed258
set_option autoImplicit false
namespace KWJoint681
theorem scalarData_of_four
    (h1 : KWEHead511.E1Bdd480) (ha : KWEHead511.E2a480)
    (hb : KWEHead511.E2b480) (hc : KWEHead511.E2c480) :
    ∃ d : KWTargetApproximation.Data,
      KWTargetApproximation.ValidData d ∧ KWMinimumTarget.ScalarData d :=
  KWE2cRed258.scalarData_of_literature_five h1 ha hb hc
    (KWScalarSchauderFiniteInduction102.e2d491_of_schauder hc)
theorem scalarData_of_four_smooth
    (h1 : KWE1Bdd300.E1BddSmooth) (ha : KWEHead511.E2a480)
    (hb : KWEHead511.E2b480) (hc : KWEHead511.E2c480) :
    ∃ d : KWTargetApproximation.Data,
      KWTargetApproximation.ValidData d ∧ KWMinimumTarget.ScalarData d :=
  KWJoin537.scalarData_of_literature_smooth300 h1 ha hb hc
    (KWE2cRed258.e2c491_of_e2c480 hc)
    (KWScalarSchauderFiniteInduction102.e2d491_of_schauder hc)
end KWJoint681
