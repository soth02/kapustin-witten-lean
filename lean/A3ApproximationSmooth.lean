import JointApproximation
import A3PhysicalNonlinear

noncomputable section
namespace KWA3ApproximationSmooth
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open scoped ContDiff

/-- Interior smoothness of the literal approximation is derived from the
valid geometry data and scalar smoothness; it is not supplied as an extra
analytic assumption. The one radius precedes every amplitude and point. -/
theorem small_approximation_smooth (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      SmoothCorrection (approximation d s) := by
  obtain ⟨rho,hrho,h⟩ := KWTargetJointApproximation.small_joint_approximation d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hs'
  intro p hp
  exact ((h s hs' p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- A common small amplitude radius supplies both the actual geometry and
the actual smooth background used in the physical weak equation. -/
theorem small_geometry_and_approximation_smooth (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ValidGeometry d s ∧ SmoothCorrection (approximation d s) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rs,hrs,hsm⟩ := small_approximation_smooth d hd hs
  refine ⟨min rg rs,lt_min hrg hrs,?_⟩
  intro s hs'
  exact ⟨(hg s (hs'.trans_le (min_le_left _ _))).1,
    hsm s (hs'.trans_le (min_le_right _ _))⟩

end KWA3ApproximationSmooth
