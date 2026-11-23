import Potential330

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWPairConsumer330
open KWSzaHtail258 KWStaticKWAlgebra KWPrincipalSymbol KWA3StaticSlices
open KWA3StaticTimeSplit KWPairPrincipal314

noncomputable def valA (z : Fin 8 → Vec) : Fields := fun i => z (Fin.castAdd 4 i)
noncomputable def valB (z : Fin 8 → Vec) : Fields := fun i => z (Fin.natAdd 4 i)

/-- Literal actual-background consumer; no supplier alias occurs in this body. -/
noncomputable def potential (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z : CValue) : CValue :=
  complexify
    (normalize (orderedRows ((staticSliceBackground d).1 x)
      ((staticSliceBackground d).2 x) (valA (reSlots z)) (valB (reSlots z)) 0 0))
    (normalize (orderedRows ((staticSliceBackground d).1 x)
      ((staticSliceBackground d).2 x) (valA (imSlots z)) (valB (imSlots z)) 0 0))

theorem potential_eq (d : KWTargetApproximation.Data) (x : SpatialPoint) (z : CValue) :
    potential d x z = KWPairPotential330.potential d x z := rfl

/-- Actual potential clause of INPUT2-R5-CORE-PAIRING-Lean. -/
theorem potential_clause (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z w : CValue) : ⟪potential d x z, w⟫_ℂ = ⟪z, potential d x w⟫_ℂ := by
  simpa only [potential_eq] using KWPairPotential330.actual_potential_symmetric d x z w

end KWPairConsumer330
