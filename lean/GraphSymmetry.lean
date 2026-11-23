import CoreSymmetry
import GraphSymmetryExtension

/-! # Packet 021 consumer: unconditional symmetry on the actual completed graph

`actual_symmetricPair : SymmetricPair J B` with the accepted `G` (maximum product norm), `J` (011) and `B`
(014).  It is Helper B's extension `symmetricPair_of_core` applied to the parent's `coreSymmetric`.  No
Hilbert norm on `G`, no density of `J '' G` in `ValueL2`, no self-adjointness, and neither remaining estimate
premise (`AngularFormNonneg`, `AngularGraphBound`) is used or supplied. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreSymmetry

open KWAngularClosedGraph KWAngularOperator KWCRadialInterface
open scoped RealInnerProductSpace InnerProductSpace

/-- **Supplied symmetry premise of the conditional energy estimate.** -/
theorem actual_symmetricPair :
    KWCRadialInterface.SymmetricPair KWAngularClosedGraph.J KWAngularOperator.B :=
  symmetricPair_of_core coreSymmetric

/-- Literal unfolding, for downstream readers. -/
theorem actual_symmetricPair_apply (x y : G) : ⟪J x, B y⟫_ℝ = ⟪B x, J y⟫_ℝ :=
  actual_symmetricPair x y

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.actual_symmetricPair
#print axioms KWAngularCoreSymmetry.actual_symmetricPair_apply
