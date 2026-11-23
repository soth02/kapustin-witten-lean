import Input1PrincipalConjugation047
import Input1LowerTranspose047
import Input1DiskFormulaReduce051
set_option autoImplicit false
open scoped BigOperators
namespace Input1DiskFormula047

theorem lambda_split (lambda : ℝ) (k : Fin 6) (z : RegularDistribution1545.E) :
    Input1ActualSmooth1565.realCoeff lambda k z =
      Input1ActualSmooth1565.realCoeff 0 k z -
        (if k = 0 then lambda ^ 2 else 0) • Input1ActualSmooth1565.idM := Input1DiskFormulaReduce051.lambda_split lambda k z

theorem disk_formula (lambda : ℝ)
    (F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : RegularDistribution1545.I,
      ContDiffOn ℝ 2 (fun y => F y i) RegularDistribution1545.B)
    (z : RegularDistribution1545.E) (hz : z ∈ RegularDistribution1545.B)
    (j : RegularDistribution1545.I) :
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
            (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1))) =
    (Input1ActualSmooth1565.height z)⁻¹ *
      (-(∑ l : Fin 3, fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.height y' * F y' j) y
          (Input1ChartLaplacian1570.V y l)) z (Input1ChartLaplacian1570.V z l)) +
        (∑ l : Fin 3, ∑ i : RegularDistribution1545.I,
          Input1ActualSmooth1565.Bfirst (Input1ActualSmooth1565.graphVec z) l j i *
            ∑ b : Fin 2, Input1ActualSmooth1565.v z l b *
              fderiv ℝ (fun y => Input1ActualSmooth1565.height y * F y i) z
                (TransposeTest1562.basis b)) +
        ∑ i : RegularDistribution1545.I,
          Input1ActualSmooth1565.Bzero (Input1ActualSmooth1565.graphVec z) j i *
            (Input1ActualSmooth1565.height z * F z i)) -
      lambda ^ 2 * F z j := by
  rw [Input1DiskFormulaReduce051.disk_formula_reduce lambda F hF z hz j,
    Input1PrincipalConjugation047.principal_conjugation (fun y => F y j) (hF j) z hz,
    Input1LowerTranspose047.lower_transpose F (fun i => (hF i).of_le (by norm_num)) z hz j]
  ring

end Input1DiskFormula047
