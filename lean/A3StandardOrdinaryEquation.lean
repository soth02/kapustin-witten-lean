import A4NahmPhysicalConnection
import A3NormalizedEquation

/-! The literal ordinary reference becomes the fixed Cartesian Nahm model in
the actual solved correction equation. The original forcing remains explicit. -/
noncomputable section
namespace KWA3StandardOrdinaryEquation
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWAlignedAugmentedSource KWQuadraticEnergy KWA1Operator KWA1BackgroundInteraction
open KWA3GaugeRotation KWA3GaugeActualFirstJets KWA3RotationPhysical
open KWA4NahmPhysicalConnection KWA3NormalizedEquation

/-- One small radius precedes the bend, background and correction. All eight
rows are retained. No parametrix, inverse, boundary estimate or nonlinear
gauge-curvature identity is assumed. -/
theorem small_standard_ordinary_equation (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀B v : Correction,∀p : Point,p∈halfSpace →
      boundaryPoint p∈physicalOrdinary d s →
      DifferentiableAt ℝ (correctionValue B) p →
      DifferentiableAt ℝ (correctionValue v) p →
      augmentedSource B v p=0 →
      physicalLinear standardReference (normalizeCorrection d s v) p =
        fun r => inverseLinear d s (chartPoint d s p)
          ((-augmentedSource B 0 p-quadraticOutput v p+
            boundedInteraction (correctionValue (ordinaryReference d s-B) p)
              (correctionValue v p)) r) := by
  obtain ⟨re,hre,he⟩ := small_actual_normalized_correction_equation d hd
  obtain ⟨rr,hrr,hr⟩ := small_normalize_ordinary_reference d hd
  refine ⟨min re rr,lt_min hre hrr,?_⟩
  intro s hs B v p hp ho hB hv hsolve
  have eqn := he s (hs.trans_le (min_le_left _ _)) B (ordinaryReference d s) v p ho hB hv hsolve
  have ref := hr s (hs.trans_le (min_le_right _ _)) p hp ho
  have ha := congrArg Prod.fst ref
  have hphi := congrArg Prod.snd ref
  simp only [Prod.fst,Prod.snd] at ha hphi
  simpa only [physicalLinear,ha,hphi] using eqn

end KWA3StandardOrdinaryEquation
