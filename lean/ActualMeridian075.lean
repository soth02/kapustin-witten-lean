/-
Packet 075 PRIMARY TARGET: the actual selected-mode meridian pointwise density.

Every hypothesis of `KWAssembly075.conditional_meridian_density075` is discharged here
from the three compiled lane results.  The final statement assumes only genuine
`SliceCore` fields, one common positive sampling radius, the disclosed positive
charge-one rotation law `ModeOneTrace070`, and an interior height `0 < h < 1`.
There is NO assumed derivative match, coefficient map, pointwise density equality,
integrability or positivity premise.
-/
import Assembly075
import MeridianChain075
import ModeDerivative075
import AzimuthChain075

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWActualMeridian075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv KWDeriv075
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWAssembly075 KWLaneA075 KWLaneB075 KWLaneC075
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The actual coefficient functions are smooth: the ONLY place `SliceCore` is used, and
it is used for exactly what it says (the `ContDiff` clause, via accepted 070). -/
theorem smooth_coeff075 (v : SliceCorrection) (hv : SliceCore v) (j : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => sliceCoefficient v z (slot070 j)) :=
  contDiff_coeff070 v hv (slot070 j)

/-! ## The primary theorem -/

/-- **Packet 075 primary target.**  For two actual core slices sampled at one common
positive radius whose complexified angular trace obeys the disclosed positive charge-one
rotation law, the sum of the two literal physical Hilbert densities
`‖S + R042‖² + ⟪Γ(n) (S + R042), value⟫` at the meridian sphere point of interior height
`h` equals the accepted profile density `density067` of the actual trace profile at `h`. -/
theorem actual_meridian_density075
    (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hr : 0 < r) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    E075 vR r (omega075 hh0 hh1) + E075 vI r (omega075 hh0 hh1)
      = KWGlobal067.density067 (traceProfile070 vR vI r) h := by
  have hB := mode_derivative075 vR vI r hm hh0 hh1
  -- slot 0 and slot 2: the meridian chain rule on the actual coefficients
  have hR0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * KWGlobal067.ud067 (traceProfile070 vR vI r) h j := by
    intro j
    rw [(meridian_angularDeriv075 (smooth_coeff075 vR hR j) hh0 hh1 r).1,
      ud067_eq075 vR vI r h j]
  have hR2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * KWGlobal067.ud067 (traceProfile070 vR vI r) h j := by
    intro j
    rw [(meridian_angularDeriv075 (smooth_coeff075 vR hR j) hh0 hh1 r).2,
      ud067_eq075 vR vI r h j]
  have hI0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * KWGlobal067.vd067 (traceProfile070 vR vI r) h j := by
    intro j
    rw [(meridian_angularDeriv075 (smooth_coeff075 vI hI j) hh0 hh1 r).1,
      vd067_eq075 vR vI r h j]
  have hI2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * KWGlobal067.vd067 (traceProfile070 vR vI r) h j := by
    intro j
    rw [(meridian_angularDeriv075 (smooth_coeff075 vI hI j) hh0 hh1 r).2,
      vd067_eq075 vR vI r h j]
  -- slot 1: the azimuthal chain rule, with the trace derivative supplied by the mode law
  have hR1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 (KWGlobal067.u067 (traceProfile070 vR vI r) h) j
            - KWGlobal067.v067 (traceProfile070 vR vI r) h j) := by
    intro j
    rw [azimuth_angularDeriv075 (smooth_coeff075 vR hR j) hh0 hh1 r]
    congr 1
    exact (hB.1 j).deriv
  have hI1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 (KWGlobal067.v067 (traceProfile070 vR vI r) h) j
            + KWGlobal067.u067 (traceProfile070 vR vI r) h j) := by
    intro j
    rw [azimuth_angularDeriv075 (smooth_coeff075 vI hI j) hh0 hh1 r]
    congr 1
    exact (hB.2 j).deriv
  -- the two actual value lifts
  have hvR : valueOutput vR r (omega075 hh0 hh1)
      = lift073 (KWGlobal067.u067 (traceProfile070 vR vI r) h) := by
    rw [actual_value075 vR r hh0 hh1]
    exact lift073_ext (fun j => (u067_eq075 vR vI r h j).symm)
  have hvI : valueOutput vI r (omega075 hh0 hh1)
      = lift073 (KWGlobal067.v067 (traceProfile070 vR vI r) h) := by
    rw [actual_value075 vI r hh0 hh1]
    exact lift073_ext (fun j => (v067_eq075 vR vI r h j).symm)
  exact conditional_meridian_density075 vR vI r hh0 hh1 hR0 hR1 hR2 hI0 hI1 hI2 hvR hvI

end KWActualMeridian075
