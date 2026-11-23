/-
Packet 088 FROZEN DATA module.

Only the four literal abbreviations frozen in the packet-088 plan
(`work/auto-kw-angular-review-087/NEXT-PLAN.md`, section "Frozen shared interface
and accepted inputs").  Nothing is concluded here.

* `F088 p`   -- the ORIGINAL actual complexified core field of the accepted pair `p`.
* `FN088 N p`-- the same field of the accepted Fejer-averaged pair `Fejer084 N p`.
* `G088 p`   -- the accepted frame-corrected orbit `O087` as a function of the PAIR
                `(angle, point)`, i.e. the integrand of the accepted 087 integral
                representation.
* `D088 p`   -- its SPATIAL partial Frechet derivative at fixed angle, literally the
                accepted `KWSmooth082.slotFDeriv`, i.e.
                `(fderiv ℝ (G088 p) q).comp (ContinuousLinearMap.inr ℝ ℝ SpatialPoint)`.

Conventions (frozen, not to be changed by any dependent module): the interval
integrals are the ordinary oriented real Bochner interval integrals over `0..2*π`
normalised by `(2*π)⁻¹`; `K087 N` is REAL and acts on the complex fibre `Fin 24 → ℂ`
by the real scalar action `•`; the norm on `Fin 24 → ℂ` is the DEFAULT Pi norm
(a supremum norm), never an imported physical Hilbert norm.
-/
import KernelFinal087
import SmoothAverage082

set_option autoImplicit false

noncomputable section

namespace KWCompact088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff

/-- The original actual field of the pair `p`. -/
noncomputable def F088 (p : Pair084) : SpatialPoint → Fin 24 → ℂ :=
  KWActual070.complexAt070 p.1 p.2

/-- The actual field of the Fejer-averaged pair of order `N`. -/
noncomputable def FN088 (N : ℕ) (p : Pair084) : SpatialPoint → Fin 24 → ℂ :=
  KWActual070.complexAt070 (Fejer084 N p).1 (Fejer084 N p).2

/-- The accepted frame-corrected orbit, as a function of `(angle, point)`. -/
noncomputable def G088 (p : Pair084) (q : ℝ × SpatialPoint) : Fin 24 → ℂ :=
  O087 p q.1 q.2

/-- Its spatial partial derivative at fixed angle (accepted `slotFDeriv`). -/
noncomputable def D088 (p : Pair084) (q : ℝ × SpatialPoint) :
    SpatialPoint →L[ℝ] (Fin 24 → ℂ) :=
  KWSmooth082.slotFDeriv (G088 p) q

end KWCompact088
