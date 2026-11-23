import Input1HardySource068
import Input1ClassicalGerm060
import Input1FrameEnergy039
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
namespace Input1HardySlot072

theorem hardy_framed (h : IAngular) (z : SourceHS735) (f0 : Sphere → V)
    (hf : MemLp f0 2 area) (htoLp : hf.toLp f0 = sourceInclusion735 z)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) :
    ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • frame (-1) p.val (H (diskCoordinates p))‖ ^ 2) ∂area
      ≤ ENNReal.ofReal (4 * ‖z‖ ^ 2) := by
  have hrep : ∀ᵐ p ∂area,
      H (diskCoordinates p) = (sourceInclusion735 z : Sphere → V) p := by
    have hcoe := hf.coeFn_toLp
    rw [htoLp] at hcoe
    filter_upwards [hae, hcoe] with p hp hq
    exact hp.symm.trans hq.symm
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • (sourceInclusion735 z : Sphere → V) p‖ ^ 2) ∂area := by
      apply lintegral_congr_ae
      filter_upwards [hrep] with p hp
      rw [hp, norm_smul, mul_pow, norm_smul, mul_pow]
      congr 2
      exact Input1FrameEnergy039.Uinv_norm_sq p _
    _ ≤ _ := Input1HardySource068.hardy_source h z

end Input1HardySlot072
