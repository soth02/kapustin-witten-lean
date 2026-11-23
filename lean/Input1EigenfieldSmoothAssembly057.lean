import Input1PullbackCoordL1052
import Input1RealTestOfVector052
import Input1RealTestEquation051
import Input1EigenfieldRegularity055
import Input1SphereTransport054
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1EigenfieldSmoothAssembly057

theorem eigenfield_smooth_of_vector_equation
    (hER : ∀ a : TransposeTest1562.Coefficients, TransposeTest1562.SmoothCoefficients a →
      Input1PrincipalEllipticity1564.Elliptic a →
      ∀ F0 : RegularDistribution1545.E → RegularDistribution1545.I → ℂ,
        RegularDistribution1545.CoordL1 F0 →
        (∀ (i : RegularDistribution1545.I) (ψ : RegularDistribution1545.E → ℂ),
          RegularDistribution1545.IsTest ψ →
          (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
            TransposeTest1562.transposeTest a i j ψ z * F0 z j) = 0) →
        ∃ G : RegularDistribution1545.E → RegularDistribution1545.I → ℂ,
          (∀ j : RegularDistribution1545.I,
            ContDiffOn ℝ ∞ (fun z => G z j) RegularDistribution1545.B) ∧
          F0 =ᵐ[volume.restrict RegularDistribution1545.B] G)
    (f0 : Sphere → V) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0) (lambda : ℝ)
    (H2 : ∀ F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V,
      ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ RegularDistribution1545.B →
      (∫ z in RegularDistribution1545.B, ∑ j : RegularDistribution1545.I,
        Input1UpperGraphGeometry1547.pullback f0 z j *
        (∑ i : RegularDistribution1545.I,
          (Input1ActualSmooth1565.realCoeff lambda 0 z i j * F z i -
            fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i j * F y i) z
              (TransposeTest1562.basis 0) -
            fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i j * F y i) z
              (TransposeTest1562.basis 1) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i j * F y' i) y
                (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i j * F y' i) y
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i j * F y' i) y
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)))) = 0) :
    ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ ∀ᵐ p ∂area, f0 p = H (diskCoordinates p) := by
  have hL1 := Input1PullbackCoordL1052.pullback_coordL1 f0 hf0 hsq
  have hEq : ∀ (i : RegularDistribution1545.I) (ψ : RegularDistribution1545.E → ℂ),
      RegularDistribution1545.IsTest ψ →
      (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
        TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j ψ z *
          ((pullback f0 z j : ℝ) : ℂ)) = 0 := by
    intro i ψ hψ
    exact Input1RealTestEquation051.equation_of_real_tests
      (Input1ActualSmooth1565.actualCoeff lambda)
      (Input1ActualSmooth1565.actualCoeff_smooth lambda)
      (fun z j => ((pullback f0 z j : ℝ) : ℂ)) hL1 i
      (fun φ hφ hc hs => Input1RealTestOfVector052.real_tests_of_vector_equation
        f0 lambda hL1 H2 i φ hφ hc hs) ψ hψ
  obtain ⟨G, hG, hae⟩ :=
    Input1EigenfieldRegularity055.pullback_smooth_of_regularity hER f0 lambda hL1 hEq
  exact Input1SphereTransport054.sphere_smooth_ae_of_disk f0 G hG hae

end Input1EigenfieldSmoothAssembly057
