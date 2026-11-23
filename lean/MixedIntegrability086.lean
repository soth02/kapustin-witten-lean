/-
Packet 086, parent item 4a: integrability of the ACTUAL mixed polarisation density.

This is the last analytic premise `hC` of `KWFinal085.polarization085`,
`KWFinal085.two_channel_of_zero085`, `KWJoin085.mixed_sphere_integral_zero085`
and `KWJoin085.two_channel_energy085`.

Route (frozen plan, item 4 "short route"): the accepted POINTWISE polarisation
`KWFinal085.pointwise_polarization085` exhibits `C085 p q r` as the everywhere
difference `D085 (p+q) r - D085 p r - D085 q r` of three sums of `E075`
densities, each of which is `σplus`-integrable by the accepted 079 supplier
`KWFinal085.hI085`.  Integrability is then closed under subtraction and under
everywhere (hence a.e.) equality.  No totalised integral identity is used.
-/
import EnergyJoin085

set_option autoImplicit false

noncomputable section

namespace KWMixInt086

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085 KWFinal085
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace ENNReal

/-- The summed density of a single core pair is `σplus`-integrable. -/
theorem integrable_D085 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    Integrable (fun w : sphere (0 : E3) 1 => D085 p r w) σplus :=
  (hI085 p.1 hp.1 r hr).add (hI085 p.2 hp.2 r hr)

/-- **Parent item 4a.**  The actual mixed polarisation density of any two
original-core pairs at any positive radius is `σplus`-integrable. -/
theorem integrable_C085 (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) :
    Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus := by
  have hsum : Integrable
      (fun w : sphere (0 : E3) 1 =>
        D085 (p + q) r w - D085 p r w - D085 q r w) σplus :=
    ((integrable_D085 (p + q) (pairCore_add085 hp hq) r hr).sub
      (integrable_D085 p hp r hr)).sub (integrable_D085 q hq r hr)
  refine hsum.congr (Filter.Eventually.of_forall (fun w => ?_))
  show D085 (p + q) r w - D085 p r w - D085 q r w = C085 p q r w
  rw [pointwise_polarization085 wadd085 vadd085 p q hp hq r w]
  ring

end KWMixInt086
