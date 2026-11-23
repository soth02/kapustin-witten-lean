import A3ActualBackgroundHolderTransport
import A3TransportedOrdinaryAlgebra
import ActualSourceDifference

/-! All seven physical form/scalar rows and the zero affine-gauge row are
retained by the actual frame rotation followed by inverse Lie action. -/
set_option autoImplicit false
noncomputable section
namespace KWA3ActualSourceHolderTransportAlgebra
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWFrameSourceTransport
open KWActualSourceTransport KWActualSourceDifference KWA4FrameExtraction
open KWA3GaugeRotation KWA3GaugeActualFirstJets KWA3TransportedOrdinaryAlgebra
open KWA3RotationPhysical KWA3ActualSourceHolderPolynomial Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

abbrev Source7 := Fin 7 → Vec

def sourceTransport (c : Rot × Rot) (z : Source7) : Value :=
  fun r => c.2.mulVec (appendGauge (rotateSource c.1 z) 0 r)

theorem sourceTransport_smul (c : Rot × Rot) (z : Source7) (t : ℝ) :
    sourceTransport c (t • z)=t • sourceTransport c z := by
  ext r k
  fin_cases r <;>
    simp [sourceTransport,appendGauge,rotateSource,rotateTwo,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem sourceTransport_smooth : ContDiff ℝ 1
    (fun x : (Rot × Rot) × Source7 => sourceTransport x.1 x.2) := by
  have hQ (i j : Fin 3) : ContDiff ℝ 1 (fun x : (Rot × Rot) × Source7=>x.1.1 i j) :=
    (contDiff_apply _ _ j).comp ((contDiff_apply _ _ i).comp (contDiff_fst.comp contDiff_fst))
  have hR (i j : Fin 3) : ContDiff ℝ 1 (fun x : (Rot × Rot) × Source7=>x.1.2 i j) :=
    (contDiff_apply _ _ j).comp ((contDiff_apply _ _ i).comp (contDiff_snd.comp contDiff_fst))
  have hz (i : Fin 7) (j : Fin 3) : ContDiff ℝ 1 (fun x : (Rot × Rot) × Source7=>x.2 i j) :=
    (contDiff_apply _ _ j).comp ((contDiff_apply _ _ i).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro k
  fin_cases r <;>
    simp [sourceTransport,appendGauge,rotateSource,rotateTwo,KWFrameSourceTransport.minor,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail] <;>
    repeat' first | exact hQ _ _ | exact hR _ _ | exact hz _ _ |
      apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg | exact contDiff_const

def physicalSourceCoefficients (d : Data) (s : Amplitude) (p : Point) : Rot × Rot :=
  (frameMatrix3 d s (chartPoint d s p),(physicalRotation d s (boundaryPoint p)).transpose)

/-- Exact physical-coordinate identity below the actual low collar cutoff.
The first seven rows come from038; the eighth is the literal affine gauge
at zero correction. No spectral or regularity input is involved. -/
theorem small_physical_source_identity (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀_hg : ValidGeometry d s,∀p : Point,p∈halfSpace → p 3<d.Y →
      transportedResidual d s (approximation d s) p=
        sourceTransport (physicalSourceCoefficients d s p)
          (actualFrameSource d s (Function.invFun (collarMap d s) p)) := by
  obtain ⟨rho,hrho,hsource⟩ := small_bend_actual_source d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hsmall hg p hp hY
  let T := Function.invFun (collarMap d s)
  have height : T p 3=p 3 := inverse_collarMap_height d s hg.1.surjective p
  have he := hsource s hsmall (T p) (by change 0<T p 3; rw [height]; exact hp)
    (by simpa only [height] using hY)
  change KWTargetSource.approximationSource d s (collarMap d s (T p))=
    rotateSource (frameMatrix3 d s (boundaryPoint (T p))) (actualFrameSource d s (T p)) at he
  rw [Function.rightInverse_invFun hg.1.surjective p] at he
  funext r
  simp only [transportedResidual,augmented_zero,zeroGauge]
  change inverseLinear d s (chartPoint d s p)
    (appendGauge (KWTargetSource.approximationSource d s p) 0 r)=_
  rw [he]
  change (physicalRotation d s (boundaryPoint p)).transpose.mulVec
    (appendGauge (rotateSource (frameMatrix3 d s (boundaryPoint (T p)))
      (actualFrameSource d s (T p))) 0 r)=_
  rw [←inverseBoundary_at_physical_point d s hg p]
  rfl

end KWA3ActualSourceHolderTransportAlgebra
