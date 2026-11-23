/-
Packet 082 lane A, consumer form.

`SmoothAverage082` proves the general statement; this module instantiates it at the frozen
packet projector `KWProjection082.P082`, so the parent's smoothness clause is a one-liner.
It imports only the frozen data module and the lane's own supplier.
-/
import ProjectionData082
import SmoothAverage082

set_option autoImplicit false

noncomputable section

namespace KWSmooth082

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-- If the phased, rotated field is jointly `C^∞` in `(φ, z)`, then the frozen projector
`P082 f` is `C^∞` on `SpatialPoint`. -/
theorem contDiff_P082 (f : SpatialPoint → Fin 24 → ℂ)
    (h : ContDiff ℝ ∞ (fun p : ℝ × SpatialPoint =>
        KWPole066.Xi066 (-p.1) (f (KWActual070.rot070 p.1 p.2)))) :
    ContDiff ℝ ∞ (KWProjection082.P082 f) :=
  contDiff_phiAverage_smul ((2 * Real.pi)⁻¹ : ℝ)
    (fun φ (z : SpatialPoint) => KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z))) h

end KWSmooth082

#print axioms KWSmooth082.contDiff_P082
