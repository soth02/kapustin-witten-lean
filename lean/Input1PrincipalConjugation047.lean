import Input1FluxConjugation050
import Input1DivergenceSplit050
set_option autoImplicit false
open scoped BigOperators
namespace Input1PrincipalConjugation047

theorem principal_conjugation (f : RegularDistribution1545.E → ℝ)
    (hf : ContDiffOn ℝ 2 f RegularDistribution1545.B)
    (z : RegularDistribution1545.E) (hz : z ∈ RegularDistribution1545.B) :
    fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => -(1 - y' 0 ^ 2) * f y') y
        (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => 2 * y' 0 * y' 1 * f y') y
        (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => -(1 - y' 1 ^ 2) * f y') y
        (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1) -
      fderiv ℝ (fun y : RegularDistribution1545.E => 2 * y 0 * f y) z
        (TransposeTest1562.basis 0) -
      fderiv ℝ (fun y : RegularDistribution1545.E => 2 * y 1 * f y) z
        (TransposeTest1562.basis 1) =
    (Input1ActualSmooth1565.height z)⁻¹ *
      -(∑ l : Fin 3, fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
          (fun y' : RegularDistribution1545.E => Input1ActualSmooth1565.height y' * f y') y
          (Input1ChartLaplacian1570.V y l)) z (Input1ChartLaplacian1570.V z l)) := by
  let G : RegularDistribution1545.E → ℝ := fun y => Input1ActualSmooth1565.height y * f y
  have hG : ContDiffOn ℝ 2 G RegularDistribution1545.B :=
    (Input1ActualSmooth1565.height_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mul hf
  have hopen : IsOpen RegularDistribution1545.B := isOpen_lt continuous_norm continuous_const
  have hrow (b : Fin 2) :
      fderiv ℝ (fun y => (∑ c : Fin 2, Input1ChartLaplacian1570.D c
        (fun x => Input1PrincipalFlux1572.A x b c * f x) y) + 2*y b*f y) z =
      fderiv ℝ (fun y => Input1WeightedDivergence1569.density y *
        ∑ c : Fin 2, Input1PrincipalFlux1572.A y b c * Input1ChartLaplacian1570.D c G y) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact (Input1FluxConjugation050.flux_conjugation f y hy
      ((hf.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)) b).symm
  rw [Input1DivergenceSplit050.divergence_split f hf z hz]
  simp_rw [hrow]
  change -(∑ b : Fin 2, fderiv ℝ _ z _) = (Input1ActualSmooth1565.height z)⁻¹ *
    -(∑ l : Fin 3, fderiv ℝ (fun y => fderiv ℝ G y (Input1ChartLaplacian1570.V y l))
      z (Input1ChartLaplacian1570.V z l))
  rw [Input1PrincipalFlux1572.scalar_principal_flux G hG z hz,
    Input1ChartLaplacian1570.chart_tangent_square G hG z hz]
  unfold Input1WeightedDivergence1569.density
  ring

end Input1PrincipalConjugation047
