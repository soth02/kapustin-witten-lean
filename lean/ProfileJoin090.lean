/-
Packet 090, parent hypothesis-first join.

This module contains the WHOLE measure-theoretic assembly of the frozen P090
target, stated conditionally on exactly two supplier facts:

  * `hax` -- the ACTUAL axial invariance of the summed physical density:
    at EVERY interior height and EVERY longitude, the original pair density
    `D085 p r` at the rotated sphere point equals the literal winding-`m`
    profile density at that height (lanes A and B);
  * `hcont` -- `ContinuousOn (profileDensity090 m p r) (Ioo 0 1)` (lane C).

Nothing else is assumed.  In particular no integrability of the profile, no
measure identity, no endpoint condition, no sign and no cutoff appears here:
raw `IntegrableOn` of the whole signed profile density is DERIVED from the
accepted 079 signed axial transport, and the `2 * π` comes from that accepted
lemma's Fubini computation over the literal longitude interval.

`ProfileFinal090` discharges `hax` and `hcont`.  Until then this module is an
explicitly conditional partial and says so.
-/
import MixedIntegrability086
import AxialTransport079
import IntegerProfileData090

set_option autoImplicit false

noncomputable section

namespace KWJoin090

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084
open KWEnergy085 KWFinal085 KWMixInt086 KWLaneB079
open KWProfileData090
open scoped RealInnerProductSpace ENNReal

/-- The original pair energy of an actual core pair is the `σplus` integral of the
literal summed physical density.  This is the accepted 085 `Q` identity, used
separately on each of the two core components. -/
theorem energy_eq_sphere_integral090 (p : Pair084) (hp : PairCore084 p)
    (r : ℝ) (hr : 0 < r) :
    E085 p hp r hr = ∫ w : sphere (0 : E3) 1, D085 p r w ∂σplus := by
  simp only [E085, D085, hQ085 _ hp.1 r hr, hQ085 _ hp.2 r hr]
  exact (integral_add (hI085 _ hp.1 r hr) (hI085 _ hp.2 r hr)).symm

/-- **Conditional P090.**  Both frozen clauses, from the two supplier facts only. -/
theorem profile_energy_of_axial090 (p : Pair084) (hp : PairCore084 p) (m : ℤ)
    (r : ℝ) (hr : 0 < r)
    (hcont : ContinuousOn (profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1))
    (hax : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      D085 p r (w076 hh0 hh1 φ) = profileDensity090 m p r h) :
    MeasureTheory.IntegrableOn (profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1)
        MeasureTheory.volume
      ∧ E085 p hp r hr
          = (2 * Real.pi) * ∫ h in Set.Ioo (0 : ℝ) 1, profileDensity090 m p r h := by
  have hD : Integrable (fun w : sphere (0 : E3) 1 => D085 p r w) σplus :=
    integrable_D085 p hp r hr
  have htr := axial_transport079 (fun w : sphere (0 : E3) 1 => D085 p r w)
      (profileDensity090 m p r) hD hcont
      (fun {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) => hax h hh0 hh1 φ)
  refine ⟨htr.1, ?_⟩
  rw [energy_eq_sphere_integral090 p hp r hr]
  exact htr.2

end KWJoin090
