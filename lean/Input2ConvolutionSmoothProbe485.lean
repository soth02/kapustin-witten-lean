import Definitions608R277
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Convolution
namespace Input2ConvolutionSmoothProbe485
open KWSeamm280 KWSzaHtail258
theorem smooth (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho) :
    ContDiff ℝ ∞ (fun x => ∫ y, rho y • g (x - y) ∂(volume : Measure X3)) := by
  exact hrhoc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hrho
    (hg.locallyIntegrable (by norm_num))
theorem existsAt (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho) :
    ConvolutionExists rho g (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure X3) := by
  exact hrhoc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hrho.continuous
    (hg.locallyIntegrable (by norm_num))
end Input2ConvolutionSmoothProbe485
