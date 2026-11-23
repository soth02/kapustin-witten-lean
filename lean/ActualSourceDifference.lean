import ActualSourceTransport

/-! Subtract the actual static solution in reference coordinates. The PDE
input enters here, separately from the off-shell source-transport identity. -/
noncomputable section
namespace KWActualSourceDifference
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWOrdinaryFrameFields KWActualFrameDerivative KWActualSourceTransport
open KWFrameSourceTransport KWTargetSource KWMinimumTarget

def actualFrameSource (d : Data) (s : Amplitude) (p : Point) : Fin 7 → Vec :=
  KWTargetFermiResidual.frameSource
    (KWOrdinaryLeadingCancellation.frameStructure (actualSpin d s p))
    (KWOrdinaryLeadingCancellation.divergences (actualSpin d s p))
    (connectionCoefficients d s p) ((staticBackground d).2 p)
    (directionalJets d s (connectionCoefficients d s) p)
    (directionalJets d s (staticBackground d).2 p)

theorem rotateSource_identity (E : Fin 7 → Vec) : rotateSource 1 E=E := by
  ext i a
  fin_cases i <;> simp [rotateSource,rotateTwo,minor,Matrix.one_apply]

/-- The actual scalar PDE, not the leading pole cancellation, makes the
complete zero-bend source vanish. -/
theorem actual_frame_source_zero (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (p : Point)
    (hp : p∈halfSpace) (hY : p 3<d.Y) : actualFrameSource d 0 p=0 := by
  obtain ⟨rho,hrho,hsource⟩ := small_bend_actual_source d hd hs
  have hz := hsource 0 (by simpa [amplitudeSize] using hrho) p hp hY
  change approximationSource d 0 (collarMap d 0 p)=
    rotateSource (frameMatrix3 d 0 (boundaryPoint p)) (actualFrameSource d 0 p) at hz
  rw [frameMatrix3_zero,rotateSource_identity] at hz
  rw [collarMap_zero] at hz
  exact hz.symm.trans (approximationSource_zero d hs hS1 p hp)

/-- Exact starting point for the amplitude estimate: the actual source is
the rotated difference from the actual zero-bend source. No Lipschitz or
residual estimate is assumed or concluded here. -/
theorem small_bend_source_difference (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho →
      ∀p : Point, p∈halfSpace → p 3<d.Y →
        approximationSource d s (collarMap d s p)=
          rotateSource (frameMatrix3 d s (boundaryPoint p))
            (actualFrameSource d s p-actualFrameSource d 0 p) := by
  obtain ⟨rho,hrho,hsource⟩ := small_bend_actual_source d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hsmall p hp hY
  rw [actual_frame_source_zero d hd hs hS1 p hp hY,sub_zero]
  exact hsource s hsmall p hp hY

end KWActualSourceDifference
