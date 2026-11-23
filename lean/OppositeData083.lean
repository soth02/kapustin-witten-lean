import ProjectionData082
import ExpComparison066

/-! # Packet 083, frozen data: the literal opposite-winding selector

Only definitions.  `tau083` reverses the imaginary actual `SliceCorrection` of a pair;
`C083` is ordinary complex conjugation on the 24-slot fibre; `plusPair083` packages the
accepted 082 projection as an actual pair; `minusPair083` conjugates it by `tau083`.
`XiMinus083` keeps the physical finite rotation `Uc066 θ` and reverses only the scalar
phase -- it is NOT `Xi066 (-θ)`.  No property is assumed here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWOpposite083

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-- A pair of actual real/imaginary slice corrections. -/
abbrev Pair083 : Type := SliceCorrection × SliceCorrection

/-- Both components are actual global cores. -/
def PairCore083 (p : Pair083) : Prop := SliceCore p.1 ∧ SliceCore p.2

/-- Reverse the imaginary correction. -/
noncomputable def tau083 (p : Pair083) : Pair083 := (p.1, -p.2)

/-- Ordinary complex conjugation on the 24-slot fibre. -/
noncomputable def C083 (X : Fin 24 → ℂ) : Fin 24 → ℂ := fun i => star (X i)

/-- The accepted 082 projection, packaged as an actual pair. -/
noncomputable def plusPair083 (p : Pair083) : Pair083 :=
  (KWProjection082.projectedR082 p.1 p.2, KWProjection082.projectedI082 p.1 p.2)

/-- The constructed opposite-winding selector. -/
noncomputable def minusPair083 (p : Pair083) : Pair083 := tau083 (plusPair083 (tau083 p))

/-- **The literal opposite action.**  Same physical finite rotation `Uc066 θ`,
reversed scalar phase. -/
noncomputable def XiMinus083 (θ : ℝ) (X : Fin 24 → ℂ) : Fin 24 → ℂ :=
  fun i => KWPole066.Uc066 θ X i * KWPole066.Phase066 (-θ)

/-- The opposite-winding mode law at the fixed sampling radius `r`. -/
def ModeMinus083 (p : Pair083) (r : ℝ) : Prop :=
  ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 → ∀ θ : ℝ,
    X070 p.1 p.2 r (rot070 θ n) = XiMinus083 θ (X070 p.1 p.2 r n)

end KWOpposite083

#print axioms KWOpposite083.tau083
#print axioms KWOpposite083.minusPair083
#print axioms KWOpposite083.XiMinus083
#print axioms KWOpposite083.ModeMinus083
