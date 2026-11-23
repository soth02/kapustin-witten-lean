/-
Packet 079 parent join: the ACTUAL physical energy of the selected pair equals
`2π` times the accepted one-dimensional profile energy.

`conditional_physical_profile_energy079` is the pure assembly: it takes the three
lane statements as hypotheses and introduces NO further premise.  The final
`physical_profile_energy079` discharges every one of them from the compiled lane
theorems, so the displayed target carries only `SliceCore` for both fields, one
positive common sampling radius and the positive `ModeOneTrace070` law.

Nothing here re-proves integrability, chart measure or the endpoint limit; each is
imported from its owning lane.  The signed integrand is preserved throughout: no
totalisation, no absolute value, no sign premise.
-/
import ActualRotation077
import HemisphereMeasure078
import ActualModeOne070
import PositivityInterface043
import PhysicalL1_079
import AxialTransport079
import RawLimit079

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPhysical079

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWGlobal067
open scoped RealInnerProductSpace ENNReal

variable {h : ℝ}

/-! ## 1. The pure assembly -/

/-- **The parent join, with the three lane statements as explicit hypotheses.**
No premise beyond the lanes' own conclusions is introduced here; in particular no
integrability, chart-transport, limit, rotation, sign or normalisation assumption. -/
theorem conditional_physical_profile_energy079
    (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hr : 0 < r) (hm : ModeOneTrace070 vR vI r)
    (hA1 : ∀ (v : SliceCorrection) (_hv : SliceCore v) (s : ℝ) (_hs : 0 < s),
      Integrable (fun w : sphere (0 : E3) 1 => E075 v s w) σplus)
    (hA2 : ∀ (v : SliceCorrection) (hv : SliceCore v) (s : ℝ) (hs : 0 < s),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hs)
        = ∫ w : sphere (0 : E3) 1, E075 v s w ∂σplus)
    (hB : ∀ (g : sphere (0 : E3) 1 → ℝ) (f : ℝ → ℝ), Integrable g σplus →
      ContinuousOn f (Set.Ioo (0 : ℝ) 1) →
      (∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (φ : ℝ), g (w076 ht0 ht1 φ) = f t) →
      IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume ∧
        (∫ w : sphere (0 : E3) 1, g w ∂σplus)
          = (2 * Real.pi) * ∫ t in Set.Ioo (0 : ℝ) 1, f t)
    (hC1 : ContinuousOn (density067 (traceProfile070 vR vI r)) (Set.Ioo (0 : ℝ) 1))
    (hC2 : IntegrableOn (density067 (traceProfile070 vR vI r)) (Set.Ioo (0 : ℝ) 1) volume →
      (∫ t in Set.Ioo (0 : ℝ) 1, density067 (traceProfile070 vR vI r) t)
        = Q067 (traceProfile070 vR vI r)) :
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr)
      = (2 * Real.pi) * Q067 (traceProfile070 vR vI r) := by
  have hgR : Integrable (fun w : sphere (0 : E3) 1 => E075 vR r w) σplus := hA1 vR hR r hr
  have hgI : Integrable (fun w : sphere (0 : E3) 1 => E075 vI r w) σplus := hA1 vI hI r hr
  have hg : Integrable (fun w : sphere (0 : E3) 1 => E075 vR r w + E075 vI r w) σplus :=
    hgR.add hgI
  -- the 077 pointwise density at EVERY longitude is the axial hypothesis of lane B
  have hax : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (φ : ℝ),
      (fun w : sphere (0 : E3) 1 => E075 vR r w + E075 vI r w) (w076 ht0 ht1 φ)
        = density067 (traceProfile070 vR vI r) t := by
    intro t ht0 ht1 φ
    exact KWActualRot077.actual_rotated_meridian_density077 vR vI hR hI r hr hm ht0 ht1 φ
  obtain ⟨hL1, htrans⟩ :=
    hB (fun w : sphere (0 : E3) 1 => E075 vR r w + E075 vI r w)
      (density067 (traceProfile070 vR vI r)) hg hC1 hax
  have hsum :
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
        + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr)
        = ∫ w : sphere (0 : E3) 1, (E075 vR r w + E075 vI r w) ∂σplus := by
    rw [hA2 vR hR r hr, hA2 vI hI r hr]
    exact (integral_add hgR hgI).symm
  rw [hsum, htrans, hC2 hL1]

/-! ## 2. The unconditional target -/

/-- **Packet 079 primary target.**  For two actual core slices sampled at one common
positive radius whose complexified angular trace obeys the disclosed positive charge-one
rotation law, the SUM of their literal physical angular energies at the two core points
equals `2π` times the accepted improper profile energy `Q067` of their actual trace.

Every supplier hypothesis is discharged: lane A's actual `L²` integrability and `Q`
identification, lane B's signed chart transport with raw profile integrability, and
lane C's regularity and endpoint-limit identification.  The measures are the literal
`σplus` and Lebesgue measures, the norm is the literal Hilbert `ValueVec` norm, and the
integrand keeps its sign. -/
theorem physical_profile_energy079
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR)
    (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) (hr : 0 < r)
    (hm : KWActual070.ModeOneTrace070 vR vI r) :
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr)
      = (2 * Real.pi) * KWGlobal067.Q067
          (KWActual070.traceProfile070 vR vI r) :=
  conditional_physical_profile_energy079 vR vI hR hI r hr hm
    (fun _ hv _ hs => KWLaneA079.integrable_E075_079 hv hs)
    (fun _ hv _ hs => KWLaneA079.core_Q_eq_integral_E075_079 hv hs)
    (fun g f hgi hfc hax => KWLaneB079.axial_transport079 g f hgi hfc hax)
    (KWLaneC079.density_continuousOn079 vR vI hR hI r hr hm)
    (fun hL1 => KWLaneC079.raw_integral_eq_Q067_079 vR vI hR hI r hr hm hL1)

end KWPhysical079

#print axioms KWPhysical079.conditional_physical_profile_energy079
#print axioms KWPhysical079.physical_profile_energy079
