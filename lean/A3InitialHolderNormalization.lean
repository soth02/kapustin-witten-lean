import A3InitialHolderData
import A3GaugeActualFirstJets

noncomputable section
namespace KWA3InitialHolderNormalization
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA4FrameExtraction KWA3RotationHolder KWA3RotationSmooth KWA3RotationAction
open KWA3RotationPhysical KWA3GaugeActualFirstJets KWA3HolderSpace KWA3InitialHolderData Set
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

/-- The081 normalization acts on the ACTUAL smaller height window produced
by interior estimates. Membership on the entire unit-height cylinder is not
silently assumed. Only the coefficient bound is restricted from that cylinder. -/
theorem small_normalized_height_window (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → Convex ℝ K → K⊆physicalOrdinary d s →
      ∀eta : ℝ,eta≤1 → ∀a gamma : ℝ,0<gamma → gamma≤1 → ∀v : Correction,
        WeightedHolderOn (heightWindow K eta) a gamma (correctionValue v) →
        WeightedHolderOn (heightWindow K eta) a gamma
          (correctionValue (normalizeCorrection d s v)) := by
  obtain ⟨rho,hrho,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs K hK hconv hKU eta heta a gamma hg hg1 v hv
  have hgs := hgeom s hs
  have hQ := transpose_contDiffOn (physicalOrdinary d s) (physicalRotation d s)
    ((physical_rotation_smooth d s hgs.1 hgs.2.1).of_le (by simp))
  have hc := smooth_coefficient_holder (physicalOrdinary d s) K
    (fun q => (physicalRotation d s q).transpose)
    (physicalOrdinary_open d s hgs.1) hK hconv hKU hQ gamma hg hg1
  have hsub : heightWindow K eta ⊆ boundaryCylinder K := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.le.trans heta⟩
  have h := weightedHolder_bilinear (heightWindow_height K eta heta)
    boundedStateAction (weightedHolder_mono hc hsub) hv
  change WeightedHolderOn (heightWindow K eta) a gamma
    (fun p => rotateState (physicalRotation d s (boundaryPoint p)).transpose (correctionValue v p))
  simpa only [zero_add,boundedStateAction_apply] using h

end KWA3InitialHolderNormalization
