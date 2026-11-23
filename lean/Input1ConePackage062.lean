import Input1EigenfieldSmoothAssembly057
import Input1ConeFieldSmooth061
import Input1ConeEquation061
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
namespace Input1ConePackage062

theorem cone_package_of_eigenvector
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
    (lambda : ℝ)
    (hH2 : ∀ f0 : Sphere → V, Measurable f0 → Input1IntegralWeak1540.LocalSq f0 →
      Input1IntegralWeak1540.WeakOmega f0 lambda →
      ∀ F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V,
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
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)))) = 0)
    (zeta : SourceHS735)
    (hEig : sourceOmega735 zeta = lambda • sourceInclusion735 zeta) :
    ∃ f0 : Sphere → V, ∃ hf : MemLp f0 2 area, hf.toLp f0 = sourceInclusion735 zeta ∧
      ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ (∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) ∧
        ContDiffOn ℝ ∞
          (fun x : Space => ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
            (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1])))
          {x : Space | 0 < x 2} ∧
        ∀ q : Space, 0 < q 2 →
          Xi2 (fun x : Space => ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
            (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]))) q = 0 := by
  obtain ⟨f0, hmeas, hf, htoLp, hsq, hweak, -⟩ :=
    Input1IntegralWeak1540.integral_eigen_testing zeta lambda hEig
  obtain ⟨H, hH, hae⟩ :=
    Input1EigenfieldSmoothAssembly057.eigenfield_smooth_of_vector_equation hER f0 hmeas hsq lambda
      (hH2 f0 hmeas hsq hweak)
  exact ⟨f0, hf, htoLp, H, hH, hae, Input1ConeFieldSmooth061.cone_field_smooth lambda H hH,
    fun q hq => Input1ConeEquation061.cone_equation f0 lambda hweak H hH hae q hq⟩

end Input1ConePackage062
