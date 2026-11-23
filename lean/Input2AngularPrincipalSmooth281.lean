import Input2AngularGammaSmoothSupport275
import Mathlib.Analysis.Calculus.ContDiff.Basic
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators
namespace Input2AngularPrincipalSmooth281

/-- The literal ambient tangential principal expression
`q ↦ ∑ j, tangentialC q j (Df_q e_j)` is globally real-smooth, including at the origin.
Smoothness of `Df` is derived from `hf`; the coefficient is `tangentialC` at the raw
ambient point `q`, i.e. `-Γ_q P_j - q_j I`, polynomial in `q`. -/
theorem angular_principal_contDiff
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : Euc3 =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC q j
          (fderiv ℝ f q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j 1)))) := by
  have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  refine ContDiff.sum (fun j _ => ?_)
  have hD : ContDiff ℝ ∞ (fun q : Euc3 =>
      fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) :=
    hDf.clm_apply contDiff_const
  have hP : ContDiff ℝ ∞ (fun q : Euc3 =>
      KWPairPrincipal314.principal j
        (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
    have h := (Input2MovingGamma270.principalCLM j).contDiff.comp hD
    simpa only [Function.comp_def, Input2MovingGamma270.principalCLM_apply] using h
  have hG := Input2AngularGammaSmoothSupport275.contDiff_ambient_gamma _ hP
  have hcoord : ContDiff ℝ ∞ (fun q : Euc3 => q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hS : ContDiff ℝ ∞ (fun q : Euc3 =>
      ((q j : ℝ) : ℂ) •
        fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) := by
    have h := hcoord.smul hD
    simpa only [Complex.coe_smul] using h
  unfold Input2ActualAngularPrincipal268.tangentialC
  exact hG.neg.sub hS

end Input2AngularPrincipalSmooth281
