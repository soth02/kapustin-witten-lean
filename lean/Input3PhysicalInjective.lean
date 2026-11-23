import Input3FourierSeparation
import Input3OriginalModeCommutation

open KWTargetPerturbation KWXprimeU1 KWFprime255 MWLitLprimeCLM775 Set
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalInjective

/-- Global uniqueness for the actual 775 operator on the original domain, with its
projected upper trace. No Fourier-support or range hypothesis is required. -/
theorem injective : Function.Injective Lprime := by
  obtain ⟨P,F,hP,_,_,hcomm⟩ := Input3ModeCommutation.exists_commuting_projectors
  apply Input3FourierSeparation.injective_of_projection_kernel P hP
  intro n u hu
  change LprimeLin u = 0 at hu
  change LprimeLin (P n u) = 0
  rw [hcomm,hu,map_zero]

theorem kernel_eq_bot : LinearMap.ker Lprime.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr injective

/-- Equality of the source representatives on the original chart already determines
the original Xprime class, without requiring a pointwise equality off the chart. -/
theorem unique_from_source {u v : Xprime} {F : Point → KWFmu370.St}
    (hu : Input3ImageData.ImageEq F u) (hv : Input3ImageData.ImageEq F v) : u = v := by
  apply injective
  apply Subtype.ext
  apply Subtype.ext
  apply MWLitLprimePhysicalLinearMap772.FmuQ_eq_of_chart
  exact fun p hp => (hu hp).symm.trans (hv hp)

end Input3PhysicalInjective
