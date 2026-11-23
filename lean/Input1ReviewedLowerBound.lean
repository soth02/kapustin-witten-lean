import Input1SpectralRecovery
import Input1LowerBound
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open scoped BigOperators ContDiff
namespace Input1ReviewedLowerBound

abbrev DiskEllipticRegularity : Prop :=
  ∀ a : TransposeTest1562.Coefficients, TransposeTest1562.SmoothCoefficients a →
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
          F0 =ᵐ[volume.restrict RegularDistribution1545.B] G

abbrev AngularSquareInDiskCoordinates : Prop :=
  ∀ (phi : Core) (x : RegularDistribution1545.E),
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
              Input1UpperGraphGeometry1547.pullback phi.val x t

/-- Original Input 1 estimate with the model spectral hypothesis replaced by
its remaining disk regularity, coordinate and smooth cone vanishing premises. -/
theorem core_lower_bound
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (hvan : Input1SameClass.SmoothConeVanishing) (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1LowerBound.core_lower_bound hReg
    (Input1SameClass.spectral_exclusion hER hCP2 hvan) d

end Input1ReviewedLowerBound
#print axioms Input1ReviewedLowerBound.core_lower_bound
