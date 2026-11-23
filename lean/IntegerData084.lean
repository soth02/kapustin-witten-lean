/-
Packet 084 frozen DATA module.

This module contains ONLY the literal definitions frozen in the packet-084 plan
(`work/auto-kw-angular-review-083/NEXT-PLAN.md`): the integer-indexed fibre action
`Xi084`, the integer-indexed orbit average `P084`, the actual pair projector
`pairProj084`, the integer mode law `Mode084`, the single common compact carrier
`K084`, and the finite Fejer pair family `Fejer084`.

No regularity, covariance, integrability, support, positivity, orthogonality or
energy statement appears here, and nothing is concluded.  Every property of these
constants is proved in a dependent module against this frozen text.

Conventions (frozen, not to be changed by any dependent module):
* the integral is the ordinary oriented real interval Bochner integral over
  Lebesgue measure on `0..2π`;
* the finite frame is the accepted `KWPole066.Uc066 θ` at the ORIGINAL angle `θ`;
  the integer `m` enters ONLY through the scalar phase `KWPole066.Phase066 (m*θ)`.
  `Uc066 (m*θ)` is NOT used anywhere;
* the normalisation is `(2π)⁻¹` as a real scalar action on `Fin 24 → ℂ`;
* the unpacking/slot convention is the accepted 081 `sliceR081`/`sliceI081`.
-/
import OppositeData083
import ProjectionSupport082

set_option autoImplicit false

noncomputable section

namespace KWInteger084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-- The accepted actual pair type. -/
abbrev Pair084 : Type := KWOpposite083.Pair083

/-- The accepted actual global-core predicate on a pair. -/
def PairCore084 (p : Pair084) : Prop := KWOpposite083.PairCore083 p

/-- **The literal integer-winding fibre action.**  Same physical finite rotation
`Uc066 θ`; the integer index sits only in the scalar phase. -/
noncomputable def Xi084 (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) : Fin 24 → ℂ :=
  fun i => KWPole066.Uc066 θ X i * KWPole066.Phase066 ((m : ℝ) * θ)

/-- **The literal integer-indexed normalised orbit average.** -/
noncomputable def P084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (z : SpatialPoint) : Fin 24 → ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Xi084 m (-θ) (F (KWActual070.rot070 θ z))

/-- **The actual pair projector at integer winding `m`.** -/
noncomputable def pairProj084 (m : ℤ) (p : Pair084) : Pair084 :=
  (KWProjectionConsumer081.sliceR081 (P084 m (KWActual070.complexAt070 p.1 p.2)),
   KWProjectionConsumer081.sliceI081 (P084 m (KWActual070.complexAt070 p.1 p.2)))

/-- The winding-`m` mode law at the fixed sampling radius `r`, on every upper unit
direction including the pole. -/
def Mode084 (m : ℤ) (p : Pair084) (r : ℝ) : Prop :=
  ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 → ∀ θ : ℝ,
    X070 p.1 p.2 r (rot070 θ n) = Xi084 m θ (X070 p.1 p.2 r n)

/-- **The single common compact carrier.**  It depends on `p` only, never on the
winding index `m` or on the Fejer order `N`. -/
noncomputable def K084 (p : Pair084) : Set SpatialPoint :=
  KWSupport082.saturate082 (tsupport (sliceValue p.1) ∪ tsupport (sliceValue p.2))

/-- **The finite Fejer pair family** with the displayed triangular weights. -/
noncomputable def Fejer084 (N : ℕ) (p : Pair084) : Pair084 :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (1 - |(m : ℝ)| / ((N : ℝ) + 1)) • pairProj084 m p

end KWInteger084
