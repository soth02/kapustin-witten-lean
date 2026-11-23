/-
Packet 089 FINAL module: the unconditional energy limit.

Every hypothesis of `KWJoin089.conditional_fejer_energy_tendsto089` is discharged
here by the compiled lane theorems.  No premise survives.

Named consumer: `L-PHYSICAL.fourier-assembly.convergence.lean`.
What is NOT claimed: no positivity of the energy, no remaining mode sign, no
finite-energy identity for the original field, no KW existence or inverse.
-/
import EnergyJoin089
import SampledJets089
import CommonCollar089
import SignedIntegral089

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWFinal089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085 KWFinal085
open KWValueCarrier KWAngularOperator KWSingular035 KWEnergyData089
open scoped RealInnerProductSpace ENNReal

/-- **P089.**  For every actual original core pair and every fixed positive sampling
radius, the ORIGINAL signed angular energy of the Fejer average converges to the
original signed angular energy of the field itself. -/
theorem fejer_energy_tendsto089 (p : KWInteger084.Pair084)
    (hp : KWInteger084.PairCore084 p) (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto
      (fun N : ℕ => KWEnergy085.E085 (KWInteger084.Fejer084 N p)
        (KWFinal084.fejer_core084 N p hp) r hr)
      Filter.atTop (nhds (KWEnergy085.E085 p hp r hr)) := by
  refine KWJoin089.conditional_fejer_energy_tendsto089 p hp r hr ?_ ?_ ?_ ?_ ?_ ?_
  · intro VN WN V W B hB hBV hBW hV hW hIN hI0
    exact KWIntegralC089.signed_energy_tendsto089 VN WN V W B hB hBV hBW hV hW hIN hI0
  · exact KWJetsA089.sampled_value_unif089 p hp r hr
  · exact KWJetsA089.sampled_tangential_unif089 p hp r hr
  · exact KWJetsA089.sampled_bounds089 p hp r hr
  · exact KWCollarB089.rest_unif089 p hp r hr
      (KWJetsA089.sampled_value_unif089 p hp r hr).1
      (KWJetsA089.sampled_value_unif089 p hp r hr).2
  · exact KWCollarB089.rest_bound089 p hp r hr

end KWFinal089
