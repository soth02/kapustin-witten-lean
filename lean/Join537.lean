import Seam537
set_option autoImplicit false
namespace KWJoin537
open KWEHead511 KWE2499

theorem e1Lean_of_literature
    (h1 : E1Bdd480) (ha : E2a480) (hb : E2b480) (hc : E2c480) :
    KWEJoin467.E1Lean :=
  KWS4S5R4.e1Lean_of_imports_r4 h1 ha hb hc
    KWExtract526.c2Extraction KWSmooth522.c2Approximation

theorem scalarData_of_literature
    (h1 : E1Bdd480) (ha : E2a480) (hb : E2b480) (hc : E2c480)
    (hreg : E2c491) (hboot : E2d491) :
    ∃ d : KWTargetApproximation.Data,
      KWTargetApproximation.ValidData d ∧ KWMinimumTarget.ScalarData d :=
  KWE2RhsTwo.scalarData_of_E1cd_r3
    (e1Lean_of_literature h1 ha hb hc) hreg hboot
end KWJoin537
