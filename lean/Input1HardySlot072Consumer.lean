import Input1HardySlot072
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
namespace Input1HardySlot072Consumer

/-- Use-site interface: the accepted angular theorem discharges IAngular. -/
theorem hardy_framed (z : SourceHS735) (f0 : Sphere → V)
    (hf : MemLp f0 2 area) (htoLp : hf.toLp f0 = sourceInclusion735 z)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) :
    ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • frame (-1) p.val (H (diskCoordinates p))‖ ^ 2) ∂area
      ≤ ENNReal.ofReal (4 * ‖z‖ ^ 2) :=
  Input1HardySlot072.hardy_framed Input1AngularBounds034.angular_bounds z f0 hf htoLp H hae

end Input1HardySlot072Consumer
