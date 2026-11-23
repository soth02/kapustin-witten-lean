import Input1DiskResidualWeak
import Input1ConePackage062
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace
open KWISpecSourceCompletion735
namespace Input1DiskResidualCone

theorem cone_package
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
    (hCP2 : ∀ (phi : Core) (x : RegularDistribution1545.E),
      x ∈ RegularDistribution1545.B → ∀ (r : RegularDistribution1545.I),
      Input1UpperGraphGeometry1547.pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) x r =
        -(∑ l : Fin 3, fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
            (fun y' : RegularDistribution1545.E =>
              Input1UpperGraphGeometry1547.pullback phi.val y' r) y
            (Input1ChartLaplacian1570.V y l)) x (Input1ChartLaplacian1570.V x l)) +
          (∑ l : Fin 3, ∑ t : RegularDistribution1545.I,
            Input1ActualSmooth1565.Bfirst (Input1ActualSmooth1565.graphVec x) l r t *
              ∑ b : Fin 2, Input1ActualSmooth1565.v x l b *
                fderiv ℝ (fun y : RegularDistribution1545.E =>
                  Input1UpperGraphGeometry1547.pullback phi.val y t) x
                  (TransposeTest1562.basis b)) +
          ∑ t : RegularDistribution1545.I,
            Input1ActualSmooth1565.Bzero (Input1ActualSmooth1565.graphVec x) r t *
              Input1UpperGraphGeometry1547.pullback phi.val x t)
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
            (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]))) q = 0 :=
  Input1ConePackage062.cone_package_of_eigenvector hER lambda
    (fun f hf hsq hw F hs hc hsub =>
      (Input1DiskResidualWeak.weak_equation_integrable lambda hCP2 f hf hsq hw F hs hc hsub).2) zeta hEig

end Input1DiskResidualCone
#print axioms Input1DiskResidualCone.cone_package
