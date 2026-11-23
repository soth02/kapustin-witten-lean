/-
Packet 090, parent final consumer.

Lanes A and B are discharged here, so the ACTUAL axial invariance of the summed
physical density at winding `m` is UNCONDITIONAL: only `PairCore084 p`, `0 < r`
and the actual mode law `Mode084 m p r` remain.

The two frozen P090 clauses then follow from the accepted 079 signed axial
transport and the accepted 085 `Q` identity, using lane C's profile continuity.
-/
import ProfileBridge090
import ProfileJoin090
import IntegerMeridian090
import ProfileRegularity090

set_option autoImplicit false

noncomputable section

namespace KWProfileFinal090

open MeasureTheory Measure Metric Set
open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWModeRot076 KWInteger084
open KWInterface073
open KWEnergy085 KWFinal085 KWIntPhys085 KWData086 KWFinal086
open KWProfileData090 KWBridge090
open scoped RealInnerProductSpace ENNReal

/-- **Unconditional actual axial invariance at winding `m`.**  At EVERY interior
height and EVERY longitude, the original summed physical density of an actual core
pair equals the literal winding-`m` profile density at that height.  Lanes A and B
are both discharged; only core admission and the actual mode law are assumed. -/
theorem axial_invariance090 (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hm : Mode084 m p r) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    D085 p r (w076 hh0 hh1 φ) = profileDensity090 m p r h :=
  axial_of_laneA090 p hp m r hm
    (fun h' hh0' hh1' => KWLaneA090.W075_omega_eq_WRm090 p hp m r hm hh0' hh1')
    (fun h' hh0' hh1' => KWLaneA090.W075_omega_eq_WIm090 p hp m r hm hh0' hh1')
    h hh0 hh1 φ

/-- **Both frozen P090 clauses, conditional only on lane C's profile continuity.** -/
theorem profile_energy_of_continuity090 (p : Pair084) (hp : PairCore084 p) (m : ℤ)
    (r : ℝ) (hr : 0 < r) (hm : Mode084 m p r)
    (hcont : ContinuousOn (profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1)) :
    MeasureTheory.IntegrableOn (profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1)
        MeasureTheory.volume
      ∧ E085 p hp r hr
          = (2 * Real.pi) * ∫ h in Set.Ioo (0 : ℝ) 1, profileDensity090 m p r h :=
  KWJoin090.profile_energy_of_axial090 p hp m r hr hcont
    (fun h hh0 hh1 φ => axial_invariance090 p hp m r hm h hh0 hh1 φ)

/-! ## The two frozen P090 clauses, every supplier discharged -/

/-- **P090, clause 1.**  Raw Lebesgue integrability of the WHOLE signed winding-`m`
profile density on the original OPEN height interval.  No cutoff, no improper
limit, no separation into summands. -/
theorem profile_integrable090 (p : Pair084) (hp : PairCore084 p) (m : ℤ)
    (r : ℝ) (hr : 0 < r) (hm : Mode084 m p r) :
    MeasureTheory.IntegrableOn (profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
  (profile_energy_of_continuity090 p hp m r hr hm
    (KWLaneC090.profileDensity_continuousOn090 p hp m r hr)).1

/-- **P090, clause 2.**  The ORIGINAL physical pair energy of an actual core pair
carrying integer winding `m`, at the fixed physical sampling radius `r`, is exactly
`2 * π` times the Lebesgue integral of the explicit signed matrix profile density
over the open height interval. -/
theorem physical_profile_energy090 (p : Pair084) (hp : PairCore084 p) (m : ℤ)
    (r : ℝ) (hr : 0 < r) (hm : Mode084 m p r) :
    E085 p hp r hr
      = (2 * Real.pi) * ∫ h in Set.Ioo (0 : ℝ) 1, profileDensity090 m p r h :=
  (profile_energy_of_continuity090 p hp m r hr hm
    (KWLaneC090.profileDensity_continuousOn090 p hp m r hr)).2

#print axioms profile_integrable090
#print axioms physical_profile_energy090

end KWProfileFinal090
