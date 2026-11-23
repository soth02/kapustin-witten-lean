import A3TransportedOrdinaryAlgebra

noncomputable section
namespace KWA3TransportedOrdinaryRegularity
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA4FrameExtraction KWA3RotationHolder KWA3RotationAction KWA3RotationPhysical
open KWA3GaugeActualFirstJets Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

/-- The actual homogeneous normalization is differentiable at every ordinary
physical point where the original correction is. No global phase smoothness
across the omitted roots is assumed. -/
theorem small_normalized_differentiable (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,∀p : Point,boundaryPoint p∈physicalOrdinary d s →
      DifferentiableAt ℝ (correctionValue v) p →
      DifferentiableAt ℝ (correctionValue (normalizeCorrection d s v)) p := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs v p hp hv
  have hgs := hg s hs
  have hQ := transpose_contDiffOn (physicalOrdinary d s) (physicalRotation d s)
    ((physical_rotation_smooth d s hgs.1 hgs.2.1).of_le (by simp))
  have hQa := ((hQ _ hp).contDiffAt ((physicalOrdinary_open d s hgs.1).mem_nhds hp)).differentiableAt (by simp)
  have hQp := hQa.comp p (boundaryPoint_smooth.differentiable (by simp) p)
  have h := (boundedStateAction.differentiableAt.comp p hQp).clm_apply hv
  change DifferentiableAt ℝ
    (fun p => rotateState (physicalRotation d s (boundaryPoint p)).transpose (correctionValue v p)) p
  simpa only [boundedStateAction_apply] using h

end KWA3TransportedOrdinaryRegularity
