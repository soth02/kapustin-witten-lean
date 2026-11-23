/-
Packet 085 frozen DATA module.

This module contains ONLY the three literal definitions frozen in the packet-085
plan (`work/auto-kw-angular-review-084/NEXT-PLAN.md`): the pair energy `E085`, the
summed pointwise physical density `D085`, and the mixed polarisation density
`C085`.

No covariance, cancellation, integrability, transport, additivity or positivity
statement appears here, and nothing is concluded.  Every property of these
constants is proved in a dependent module against this frozen text.

Conventions (frozen, not to be changed by any dependent module):
* `E085` is the ORIGINAL signed graph energy `KWAngularCoreEnergy.Q` at the two
  actual graph points `KWAngularClosedGraph.corePoint`, never a Fourier sum;
* every bracket is the REAL Hilbert inner product on `ValueVec`, never a Pi
  supremum norm;
* `w` coerces to `E3` inside `KWAngularOperator.gammaFiber`;
* sphere integrals use the accepted `σplus`;
* `E085` is proof-independent by proof irrelevance (`Prop` arguments).
-/
import IntegerData084
import PhysicalProfile079

set_option autoImplicit false

noncomputable section

namespace KWEnergy085

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace ENNReal

/-- **The literal pair energy.**  The sum of the two ORIGINAL signed graph energies
at the two actual core points of the pair at one common positive radius. -/
noncomputable def E085 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) : ℝ :=
  KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hp.1 hr)
    + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hp.2 hr)

/-- **The summed physical pointwise density of a pair** at one sphere direction. -/
noncomputable def D085 (p : Pair084) (r : ℝ) (w : sphere (0 : E3) 1) : ℝ :=
  E075 p.1 r w + E075 p.2 r w

/-- **The literal mixed polarisation density** of two pairs at one sphere
direction, with both signed gamma cross terms retained on each component. -/
noncomputable def C085 (p q : Pair084) (r : ℝ) (w : sphere (0 : E3) 1) : ℝ :=
  2 * (@inner ℝ _ _ (W075 p.1 r w) (W075 q.1 r w))
    + (@inner ℝ _ _ (gammaFiber (w : E3) (W075 p.1 r w)) (valueOutput q.1 r w))
    + (@inner ℝ _ _ (gammaFiber (w : E3) (W075 q.1 r w)) (valueOutput p.1 r w))
    + 2 * (@inner ℝ _ _ (W075 p.2 r w) (W075 q.2 r w))
    + (@inner ℝ _ _ (gammaFiber (w : E3) (W075 p.2 r w)) (valueOutput q.2 r w))
    + (@inner ℝ _ _ (gammaFiber (w : E3) (W075 q.2 r w)) (valueOutput p.2 r w))

end KWEnergy085
