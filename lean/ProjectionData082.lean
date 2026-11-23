/-
Packet 082 frozen DATA module.

This module contains the literal definition of the packet-082 projector `P082` and its two
actual `SliceCorrection` components, and NOTHING else: no regularity, covariance,
integrability, support, positivity or mode assumption, and no conclusion.  Every property of
these three constants is proved in a dependent module against this frozen text.

The integral is the ordinary oriented interval Bochner integral over the real Lebesgue
measure on `0..2π`, the phase is the WHOLE frozen `KWPole066.Xi066 (-φ)`, and the
normalisation is `(2π)⁻¹` as a real scalar action on `Fin 24 → ℂ`.
-/
import ProjectionConsumer081
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

noncomputable section

namespace KWProjection082

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-- **The literal normalised orbit average.** -/
noncomputable def P082 (f : SpatialPoint → Fin 24 → ℂ)
    (z : SpatialPoint) : Fin 24 → ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) •
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z))

/-- The real-part actual slice correction of the average. -/
noncomputable def projectedR082 (vR vI : SliceCorrection) : SliceCorrection :=
  KWProjectionConsumer081.sliceR081 (P082 (KWActual070.complexAt070 vR vI))

/-- The imaginary-part actual slice correction of the average. -/
noncomputable def projectedI082 (vR vI : SliceCorrection) : SliceCorrection :=
  KWProjectionConsumer081.sliceI081 (P082 (KWActual070.complexAt070 vR vI))

end KWProjection082
