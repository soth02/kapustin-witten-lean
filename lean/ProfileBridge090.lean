/-
Packet 090, parent step 2: lane B is DISCHARGED.

`KWAxial090.axial_of_lanes090` had three open hypotheses.  Lane B's compiled
`KWLaneB090.generic_rotated_density090_final` and `KWLaneB090.density_meridianM090`
discharge two of them here, unconditionally and for every integer `m`.

What remains open below is exactly lane A: the two ACTUAL meridian `W075`
formulas at winding `m`.  Nothing else is assumed.
-/
import ProfileAxial090
import IntegerDensity090

set_option autoImplicit false

noncomputable section

namespace KWBridge090

open MeasureTheory Measure Metric Set
open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWModeRot076 KWInteger084
open KWInterface073
open KWEnergy085 KWFinal085 KWIntPhys085 KWData086 KWFinal086
open KWProfileData090 KWAxial090
open scoped RealInnerProductSpace ENNReal

/-- Lane B's generic paired rotation invariance, in the parent's binder shape. -/
theorem genericRotation090 : GenericRotation090 :=
  fun vR vI r _h hh0 hh1 φ c s hcs A B LU LV hWR hWI hvR hvI =>
    KWLaneB090.generic_rotated_density090_final vR vI r hh0 hh1 φ c s hcs
      A B LU LV hWR hWI hvR hvI

/-- Lane B's winding-`m` finite-sum / Hilbert density bridge, in the parent's shape. -/
theorem densityBridge090 : DensityBridge090 :=
  fun h hh0 hh1 m u v ud vd => KWLaneB090.density_meridianM090 hh0 hh1 m u v ud vd

/-- **Axial invariance, lane B discharged.**  Only lane A's two meridian `W075`
formulas remain open. -/
theorem axial_of_laneA090
    (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    (hAR : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1),
      W075 p.1 r (omega075 hh0 hh1)
        = WR073 h (s075 h) (uMer086 p r h)
            (fun j => (m : ℝ) * vMer086 p r h j) (du086 p r h))
    (hAI : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1),
      W075 p.2 r (omega075 hh0 hh1)
        = WI073 h (s075 h) (fun j => (m : ℝ) * uMer086 p r h j)
            (vMer086 p r h) (dv086 p r h))
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    D085 p r (w076 hh0 hh1 φ) = profileDensity090 m p r h :=
  axial_of_lanes090 genericRotation090 densityBridge090 p hp m r hm hAR hAI h hh0 hh1 φ

end KWBridge090
