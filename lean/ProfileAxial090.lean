/-
Packet 090, parent integration step: the ACTUAL axial invariance of the summed
physical density at winding `m`, stated conditionally on the three lane facts.

Everything that is NOT a lane fact is discharged here from the accepted chain:
the winding-`m` `W075` covariance (086), the winding-`m` value covariance and the
two meridian value identities (085), and the Pythagorean identity for the phase
`c = cos (m φ)`, `s = sin (m φ)`.  The integer `m` enters only through that
scalar phase; the frame rotation `UH076 φ` is NOT re-indexed by `m`.

The three open hypotheses are exactly the lane deliverables:
  `hgen`  -- lane B's generic paired signed-density rotation invariance for
             any `c, s` with `c^2 + s^2 = 1`;
  `hAR`, `hAI` -- lane A's actual meridian `W075` formulas at winding `m`;
  `hB1`   -- lane B's winding-`m` finite-sum / Hilbert density bridge.
-/
import EnergyFinal086
import IntegerProfileData090

set_option autoImplicit false

noncomputable section

namespace KWAxial090

open MeasureTheory Measure Metric Set
open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWModeRot076 KWInteger084
open KWInterface073
open KWEnergy085 KWFinal085 KWIntPhys085 KWData086 KWFinal086
open KWProfileData090
open scoped RealInnerProductSpace ENNReal

/-- Lane B's generic rotation invariance, as an explicit-binder hypothesis. -/
abbrev GenericRotation090 : Prop :=
  ∀ (vR vI : SliceCorrection) (r : ℝ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ c s : ℝ), c ^ 2 + s ^ 2 = 1 → ∀ (A B LU LV : ValueVec),
    W075 vR r (w076 hh0 hh1 φ) = UH076 φ (c • A + (-s) • B) →
    W075 vI r (w076 hh0 hh1 φ) = UH076 φ (s • A + c • B) →
    valueOutput vR r (w076 hh0 hh1 φ) = UH076 φ (c • LU + (-s) • LV) →
    valueOutput vI r (w076 hh0 hh1 φ) = UH076 φ (s • LU + c • LV) →
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = ‖A‖ ^ 2 + ‖B‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV)

/-- Lane B's winding-`m` finite-sum / Hilbert density bridge, as a hypothesis.
Note that the two signed Gamma cross terms carry the UNSCALED `u` and `v`. -/
abbrev DensityBridge090 : Prop :=
  ∀ (h : ℝ), 0 < h → h < 1 → ∀ (m : ℤ) (u v ud vd : Fin 24 → ℝ),
    density090 m h (Real.sqrt (1 - h ^ 2)) u v ud vd
      = ‖WR073 h (s075 h) u (fun j => (m : ℝ) * v j) ud‖ ^ 2
        + ‖WI073 h (s075 h) (fun j => (m : ℝ) * u j) v vd‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h))
            (WR073 h (s075 h) u (fun j => (m : ℝ) * v j) ud)) (lift073 u))
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h))
            (WI073 h (s075 h) (fun j => (m : ℝ) * u j) v vd)) (lift073 v))

/-- **Conditional axial invariance.**  At EVERY interior height and EVERY longitude
the original summed physical density equals the literal winding-`m` profile density
at that height, given the three lane facts and the actual mode law only. -/
theorem axial_of_lanes090 (hgen : GenericRotation090) (hB1 : DensityBridge090)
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
    D085 p r (w076 hh0 hh1 φ) = profileDensity090 m p r h := by
  have hpy : Real.cos ((m : ℝ) * φ) ^ 2 + Real.sin ((m : ℝ) * φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hWR := W_cov086_R p hp m r hm hh0 hh1 φ
  have hWI := W_cov086_I p hp m r hm hh0 hh1 φ
  have hvR := valueR_cov085 p r m hm hh0 hh1 φ
  have hvI := valueI_cov085 p r m hm hh0 hh1 φ
  rw [valueR_omega085 p r m hm hh0 hh1, valueI_omega085 p r m hm hh0 hh1] at hvR hvI
  rw [hAR h hh0 hh1, hAI h hh0 hh1] at hWR hWI
  have hsum := hgen p.1 p.2 r h hh0 hh1 φ _ _ hpy _ _
      (lift073 (uMer085 p r h)) (lift073 (vMer085 p r h)) hWR hWI hvR hvI
  simp only [D085]
  rw [hsum, profileDensity090, hB1 h hh0 hh1 m (uMer086 p r h) (vMer086 p r h)
    (du086 p r h) (dv086 p r h), uMer086, vMer086]

end KWAxial090
