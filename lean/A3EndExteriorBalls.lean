import A3EndExteriorSupport

noncomputable section
namespace KWA3EndExteriorBalls
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWA3EuclideanCoordinates
open KWA3EndExteriorGeometry KWA3EndExteriorSupport KWA3ConstantPrincipalRows
open KWA3HeightForcingLp Set Filter
open scoped Topology

/-- Actual physical exterior height balls have identically zero forcing.
The radius is full four-dimensional and is independent of the amplitude. -/
theorem actual_exterior_height_balls (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : Amplitude, ValidGeometry d s → ∀ p ∈ halfSpace,
      R < radius p → ∀ q ∈ euclideanBall p (p 3/4),
        correctionValue (approximation d s) q = correctionValue (staticBackground d) q ∧
        (fun z => correctionValue (approximation d s) z) =ᶠ[𝓝 q]
          (fun z => correctionValue (staticBackground d) z) ∧
        physicalCoefficient (approximation d s) q = physicalCoefficient (staticBackground d) q ∧
        physicalForcing (approximation d s) q = 0 := by
  obtain ⟨R,hR,h⟩ := actual_exterior d hd hI
  refine ⟨(4/3 : ℝ)*R,mul_pos (by norm_num) hR,?_⟩
  intro s hg p hp hr q hq
  have hqr := height_ball_outside R p hp hr q hq
  have hqy := (KWA3HeightBallWeight.height_ball_bounds p q hp hq).1
  obtain ⟨hv,hn,hf⟩ := h s hg q hqy hqr
  refine ⟨hv,hn,?_,hf⟩
  unfold physicalCoefficient
  rw [hv]

theorem actual_exterior_rescaled_forcing (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : Amplitude, ValidGeometry d s → ∀ p ∈ halfSpace,
      R < radius p → ∀ z ∈ normalizedBall,
        rescaledForcing p (physicalForcing (approximation d s)) z = 0 := by
  obtain ⟨R,hR,h⟩ := actual_exterior_height_balls d hd hI
  refine ⟨R,hR,?_⟩
  intro s hg p hp hr z hz
  have hq : p+p 3 • z ∈ euclideanBall p (p 3/4) := by
    rw [←KWA3CriticalGeometry.dilationTranslation_image p (p 3) hp]
    exact ⟨z,hz,rfl⟩
  have hf := (h s hg p hp hr _ hq).2.2.2
  simp [rescaledForcing,hf]

end KWA3EndExteriorBalls
