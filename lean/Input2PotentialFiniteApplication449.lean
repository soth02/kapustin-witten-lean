import Input2PotentialFiniteRowControls449

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace Input2PotentialFiniteApplication449
open KWSzaHtail258 KWA3StaticSlices Input2PotentialFiniteRowControls449

/-- The unchanged original consumer telescope, used by an importing application. -/
theorem original_application (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z w : CValue) :
    ⟪KWPairConsumer330.potential d x z, w⟫_ℂ =
      ⟪z, KWPairConsumer330.potential d x w⟫_ℂ :=
  KWPairConsumer330.potential_clause d x z w

/-- The original fixture supplies a nonzero finite control at positive height. -/
theorem positive_height_value :
    ⟪KWPairConsumer330.potential datum (point 3) seed, probe⟫_ℂ =
      93 - 3 * Complex.I := fixture_left 3

/-- The same algebraic control at the totalized boundary point. -/
theorem boundary_value :
    ⟪KWPairConsumer330.potential datum (point 0) seed, probe⟫_ℂ =
      93 - 3 * Complex.I := fixture_left 0

end Input2PotentialFiniteApplication449
