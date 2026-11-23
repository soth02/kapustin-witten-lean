import Input3MovingAssembly
import Input3MovingNormalEndpoint
open MWLitSmoothCutoffAdmissibility1197 Input3Shell
set_option autoImplicit false
namespace Input3EntireFarMoments

theorem moving {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ D : ℝ, 0<D ∧ Input3LastFarEstimate.Movement ζ (1/2048) D := by
  obtain ⟨V,hV,H⟩ := Input3MovingNormal.vertical hζ
  exact Input3MovingAssembly.movement hζ hV.le H

theorem far_moments {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, FarMoments ζ B := by
  obtain ⟨_,_,H⟩ := moving hζ
  exact Input3LastFarEstimate.far_of_movement hζ (by norm_num) H

end Input3EntireFarMoments
