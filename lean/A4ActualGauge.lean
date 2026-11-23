import A4PhaseCurve
import A4BodyWithin
import A4BoundaryPhaseLoop
import A4OrdinaryOmega
import A4LoopGauge

noncomputable section
set_option maxHeartbeats 0
namespace KWA4ActualGauge
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4PhaseGauge KWA4PhaseJet
open KWA4Fixtures KWA4FrameExtraction KWA4BodyFrame KWA4BodyWithin KWA4PhaseCurve
open KWA4BoundaryPhase KWA4OrdinaryConnection KWA4LoopGauge Set
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- A single-valued gauge. Only the normalized polynomial phase occurs;
there is no choice of argument or half-angle around a knot. -/
def actualGauge (d : Data) (s : Amplitude) (q : BoundaryPoint) : Mat :=
  spin (scalarPart (frameMatrix3 d s q))
    (-rotation (phaseC d q) (phaseS d q) (vectorPart (frameMatrix3 d s q)))

theorem gauge_regular (d : Data) (s : Amplitude)
    (ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => scalarPart (frameMatrix3 d s q)))
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => vectorPart (frameMatrix3 d s q))) :
    ContDiffOn ℝ 1 (actualGauge d s) (ordinaryBoundary d) := by
  have hphase := phase_regular d
  exact spin_regular_on _ _ _ (ha.of_le (by simp)).contDiffOn
    (rotation_regular_on _ _ _ _ hphase.1 hphase.2 (hv.of_le (by simp)).contDiffOn).neg

theorem gauge_unit (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d)
    (hu : (scalarPart (frameMatrix3 d s q))^2+
      KWA4Quaternion.dot (vectorPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))=1) :
    (actualGauge d s q).conjTranspose*actualGauge d s q=1 ∧
      Matrix.det (actualGauge d s q)=1 := by
  have hn : (scalarPart (frameMatrix3 d s q))^2+
      KWA4Quaternion.dot (-rotation (phaseC d q) (phaseS d q) (vectorPart (frameMatrix3 d s q)))
        (-rotation (phaseC d q) (phaseS d q) (vectorPart (frameMatrix3 d s q)))=1 := by
    have hneg (w : Vec) : KWA4Quaternion.dot (-w) (-w)=KWA4Quaternion.dot w w := by
      simp [KWA4Quaternion.dot]
    rw [hneg,rotation_dot _ _ (phase_unit d q hq)]
    exact hu
  constructor
  · exact spin_unitary _ _ hn
  · rw [actualGauge,spin_det]
    exact_mod_cast hn

end KWA4ActualGauge
