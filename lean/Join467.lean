import BarrierJoin467
set_option autoImplicit false
noncomputable section
namespace KWEJoin467
open KWCoordinateLaplacian KWDataExist212 KWMinimumTarget KWTargetApproximation KWBarrier437 KWRLap453

theorem e_join (h1 : E1Lean) (h2 : E2Lean) : EClassical := by
  obtain ⟨u, hu, heq, hs⟩ := h1 scal upper coefficient_smooth pinned_barrier_hyp
  have hm := h2 u coefficient_smooth hu heq
  refine ⟨u, hm, ?_, hs⟩
  intro p hp
  change classicalLap u p + KWPolynomialKWReconstruction.potential
    (roots (withScalar u)) p * Real.exp (-2 * u p) = 0
  rw [coefficient_independent]
  exact heq p hp

theorem scalarData_of_E12 (h1 : E1Lean) (h2 : E2Lean) :
    ∃ d : Data, ValidData d ∧ ScalarData d :=
  scalarData_of_EClassical (e_join h1 h2)

theorem E_of_E12 (h1 : E1Lean) (h2 : E2Lean) : KWBarrier437.E :=
  E_of_EClassical (e_join h1 h2)

end KWEJoin467
