import Input2InteriorConvolutionTests061
import PrincipalIBP345
import ActionDecomposition336
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Pointwise ComplexInnerProductSpace Convolution
namespace Input2InteriorConvolutionDerivatives065
open KWSeamm280 KWSzaHtail258

theorem convolution_coordinate_derivative
    (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (K : Set X3) (hK : IsCompact K)
    (hgK : ∀ᵐ x ∂(volume : Measure X3), x ∉ K → g x = 0)
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoc : HasCompactSupport rho)
    (hpos : K + tsupport rho ⊆ {x : X3 | 0 < x 2})
    (j : Fin 3) (x : X3) :
    let v : X3 → CValue :=
      fun q => ∫ y, rho y • g (q - y) ∂(volume : Measure X3)
    Integrable (fun y =>
      (fderiv ℝ rho y (Pi.single j (1 : ℝ))) • g (x - y))
      (volume : Measure X3) ∧
      KWPair336.delta j v x =
        ∫ y, (fderiv ℝ rho y (Pi.single j (1 : ℝ))) • g (x - y)
          ∂(volume : Measure X3) := by
  let L : ℝ →L[ℝ] CValue →L[ℝ] CValue := ContinuousLinearMap.lsmul ℝ ℝ
  let v : X3 → CValue :=
    fun q => ∫ y, rho y • g (q - y) ∂(volume : Measure X3)
  have hv : KWHx608.Test603 v :=
    (Input2InteriorConvolutionTests061.convolution_test603_of_essential_support
      g hg K hK hgK rho hrho hrhoc hpos).1
  let vt : KWHx612.testSpace := ⟨v, hv⟩
  have hloc : LocallyIntegrable g (volume : Measure X3) :=
    hg.locallyIntegrable (by norm_num)
  have hcont : Continuous (fderiv ℝ rho) := hrho.continuous_fderiv (by simp)
  have hc : HasCompactSupport (fderiv ℝ rho) := hrhoc.fderiv ℝ
  have hmap : Integrable (fun y => L.precompL X3
      (fderiv ℝ rho y) (g (x - y))) (volume : Measure X3) :=
    hc.convolutionExists_left (L.precompL X3) hcont hloc x
  have hdir : Integrable (fun y =>
      (fderiv ℝ rho y (Pi.single j (1 : ℝ))) • g (x - y))
      (volume : Measure X3) :=
    (hrhoc.fderiv_apply (𝕜 := ℝ) (Pi.single j (1 : ℝ))).convolutionExists_left L
      (hcont.clm_apply continuous_const) hloc x
  have hd : HasFDerivAt v ((fderiv ℝ rho ⋆[L.precompL X3, volume] g) x) x :=
    hrhoc.hasFDerivAt_convolution_left L (hrho.of_le (by simp)) hloc x
  refine ⟨hdir, ?_⟩
  change KWPrincipalIBP345.delta j vt.val x = _
  rw [KWPrincipalIBP345.delta_eq_fderiv j vt x]
  change fderiv ℝ v x (Pi.single j (1 : ℝ)) = _
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hmap]
  rfl

end Input2InteriorConvolutionDerivatives065
