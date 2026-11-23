import A3ActualCarrierLinear
import A1PullbackJets

noncomputable section
namespace KWA3AlignedPullbackSmooth
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3SmoothCoreTools
open scoped ContDiff

/-- Smoothness of the literal one-form pullback, including its Jacobian.
The supplied field is smooth only on the open half-space. -/
theorem oneFormPullback_smooth (F : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hH : Set.MapsTo F halfSpace halfSpace) (A : Field)
    (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A halfSpace) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (oneFormPullback F A) halfSpace := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro k
  apply ContDiffOn.sum
  intro j _
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p => (fderiv ℝ F p (coordinateVector i)) j) :=
    (contDiff_apply ℝ ℝ j).comp
      ((hF.fderiv_right (by simp)).clm_apply contDiff_const)
  have ha : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => A p j k) halfSpace :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA j) k
  exact hJ.contDiffOn.mul (ha.comp hF.contDiffOn hH)

theorem correctionPullback_smooth (F : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hH : Set.MapsTo F halfSpace halfSpace) (v : Correction)
    (hv : SmoothCorrection v) : SmoothCorrection (correctionPullback F v) :=
  (oneFormPullback_smooth F hF hH v.1 hv.fst).prodMk
    (oneFormPullback_smooth F hF hH v.2 hv.snd)

theorem alignment_maps_halfSpace (d : Data) (s : Amplitude) :
    Set.MapsTo (alignment d s) halfSpace halfSpace := by
  intro p hp
  simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hp

/-- Actual physical smoothness transfers to the aligned representative.
No global smoothness or finite-energy assumption is added. -/
theorem aligned_smooth (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction) (hv : SmoothCorrection v) :
    SmoothCorrection (alignedCorrection d s v) :=
  correctionPullback_smooth (alignment d s) hg.2.2.2.2.1
    (alignment_maps_halfSpace d s) v hv

end KWA3AlignedPullbackSmooth
