import Input1ActualElliptic1567
import Input1UpperGraphGeometry1547
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
namespace Input1EigenfieldRegularity055

theorem pullback_smooth_of_regularity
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
    (f0 : KWKerRealSourceBindCore717.Sphere → KWKerRealSourceBindCore717.V) (lambda : ℝ)
    (hL1 : RegularDistribution1545.CoordL1
      (fun z i => ((Input1UpperGraphGeometry1547.pullback f0 z i : ℝ) : ℂ)))
    (hEq : ∀ (i : RegularDistribution1545.I) (ψ : RegularDistribution1545.E → ℂ),
      RegularDistribution1545.IsTest ψ →
      (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
        TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j ψ z *
          ((Input1UpperGraphGeometry1547.pullback f0 z j : ℝ) : ℂ)) = 0) :
    ∃ G : RegularDistribution1545.E → RegularDistribution1545.I → ℂ,
      (∀ j : RegularDistribution1545.I,
        ContDiffOn ℝ ∞ (fun z => G z j) RegularDistribution1545.B) ∧
      ∀ᵐ z ∂(volume.restrict RegularDistribution1545.B),
        ∀ j : RegularDistribution1545.I,
          ((Input1UpperGraphGeometry1547.pullback f0 z j : ℝ) : ℂ) = G z j := by
  obtain ⟨G, hG, hFG⟩ := hER (Input1ActualSmooth1565.actualCoeff lambda)
    (Input1ActualElliptic1567.actualCoeff_smooth_elliptic lambda).1
    (Input1ActualElliptic1567.actualCoeff_smooth_elliptic lambda).2
    (fun z i => ((Input1UpperGraphGeometry1547.pullback f0 z i : ℝ) : ℂ)) hL1 hEq
  refine ⟨G, hG, ?_⟩
  filter_upwards [hFG] with z hz
  intro j
  exact congrFun hz j

end Input1EigenfieldRegularity055
