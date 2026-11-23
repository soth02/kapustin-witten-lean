import Input1DiskPointwiseApplied
import Input1DiskResidual
import Input1DensityTestLift1568
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1DiskResidualWeak

/-- Contraction of all six original real coefficient slots against a disk test. -/
noncomputable def transposePairing (lambda : ℝ) (f0 : Sphere → V)
    (F : RegularDistribution1545.E → V) (z : RegularDistribution1545.E) : ℝ :=
    ∑ j : RegularDistribution1545.I,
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
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)))

theorem weak_equation_integrable (lambda : ℝ)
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
    : ∀ f0 : Sphere → V, Measurable f0 → Input1IntegralWeak1540.LocalSq f0 →
      Input1IntegralWeak1540.WeakOmega f0 lambda →
      ∀ F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V,
      ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ RegularDistribution1545.B →
      IntegrableOn (transposePairing lambda f0 F) B ∧
      (∫ z in B, transposePairing lambda f0 F z) = 0 := by
  intro f0 hf0 hsq hweak F hFs hc hsub
  obtain ⟨phi, hF⟩ := Input1DensityTestLift1568.density_test_lift F hFs hc hsub
  have hs2 (i : RegularDistribution1545.I) : ContDiffOn ℝ 2 (fun y => F y i) B :=
    ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp hFs).contDiffOn.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hp := Input1DiskPointwiseApplied.disk_pointwise_of_formulas lambda hCP2 phi F hF hs2
  have hi := Input1DiskResidual.disk_equation_reduced f0 lambda hf0 hsq hweak phi F hF
  have point (z : E) (hz : z ∈ B) : transposePairing lambda f0 F z =
      ⟪pullback f0 z, (height z)⁻¹ • pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z -
        lambda ^ 2 • F z⟫_ℝ := by
    unfold transposePairing
    simp only [hp z hz, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    change _ = ⟪pullback f0 z j, ((height z)⁻¹ *
      pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z j - lambda^2 * F z j)⟫_ℝ
    first | rfl | exact mul_comm _ _
  exact ⟨hi.1.congr ((ae_restrict_mem Input1OriginalChartArea1559.measurable_B).mono
    (fun z hz => (point z hz).symm)),
    (setIntegral_congr_fun Input1OriginalChartArea1559.measurable_B point).trans hi.2⟩

end Input1DiskResidualWeak
#print axioms Input1DiskResidualWeak.weak_equation_integrable
