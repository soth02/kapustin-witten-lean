import Input1SameClass
import Input1DiskResidualCone
import KerRealPositiveIntervalImports941
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open scoped BigOperators ContDiff
namespace Input1SameClass

/-- Vanishing for the precise fields arising from a completed eigenvector on the closed interval.
The representative, its original class, the angular disk trace and the equation are all available
to the energy and boundary estimates in a proof of this proposition. -/
def SmoothConeVanishing : Prop :=
  ∀ (lambda : ℝ), (1 / 2 : ℝ) ≤ lambda → lambda ≤ (3 / 2 : ℝ) →
    ∀ zeta : SourceHS735, sourceOmega735 zeta = lambda • sourceInclusion735 zeta →
    ∀ (f0 : Sphere → V) (hf : MemLp f0 2 area), hf.toLp f0 = sourceInclusion735 zeta →
    ∀ H : E → V, ContDiffOn ℝ ∞ H B → (∀ᵐ p ∂area, f0 p = H (diskCoordinates p)) →
      ContDiffOn ℝ ∞ (cone lambda H) {x : Space | 0 < x 2} →
      (∀ q : Space, 0 < q 2 → Xi2 (cone lambda H) q = 0) →
      ∀ x : Space, 0 < x 2 → cone lambda H x = 0

/-- Supply disk regularity, the original coordinate square, and the remaining smooth cone
vanishing estimate to the exact source exclusion proposition used by station 1219. -/
theorem spectral_exclusion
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
    (hvan : SmoothConeVanishing) : KerRealPositiveIntervalImports941.SourceISpecPositive941 := by
  intro lambda hl hu zeta hEig
  obtain ⟨f0, hf, hclass, H, hH, hae, hsmooth, hXi⟩ :=
    Input1DiskResidualCone.cone_package hER lambda hCP2 zeta hEig
  exact recover lambda zeta f0 hf hclass H hae
    (hvan lambda hl hu zeta hEig f0 hf hclass H hH hae hsmooth hXi)

end Input1SameClass
#print axioms Input1SameClass.spectral_exclusion
