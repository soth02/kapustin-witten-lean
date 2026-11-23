import Input2BandCoreModeGap
import Input2AllFourModes
import Input2FullMeridianGap
import Input2NorthBandDensity
import Input2AngularSAActual539

set_option autoImplicit false
noncomputable section
open Input2KnotRecovery Input2ConeComparison Input2NorthBandDensity
namespace Input2BandTransfer

/-- The original angular operator is bounded below by three quarters on its whole represented core. -/
theorem original_core_gap (C : Submodule ℂ Ang) (B : C →ₗ[ℂ] C) (hC : domainLaw C) (hB : actionLaw C B) :
    ∀ u : C, (3/4 : ℝ) * ‖(u : Ang)‖ ≤ ‖(B u : Ang)‖ := by
  obtain ⟨Dcs,hDcs,Grcs,hGrcs,Wcs,hWcs,D,hrho,hW⟩ := Input2AngularSAActual539.constructed_datum
  have hm := band_mode_gap C hC B hB Dcs hDcs Grcs hGrcs Wcs hWcs D hrho hW bandCore bandCore_law
    (all_meridian_gap four_all_modes)
  exact Input2LiteralCoreGap565.literal_core_gap_cond C hC B hB Dcs hDcs Grcs hGrcs Wcs hWcs D
    hrho hW bandCore bandCore_law hm (graph_dense C B hC hB bandCore bandCore_law)

end Input2BandTransfer
