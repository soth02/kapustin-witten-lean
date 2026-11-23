import Input1DiskFormula047
import Input1DiskSquareTransfer1579
import Input1ChartLaplacian1570
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Filter Topology
open scoped BigOperators
namespace Input1DiskPointwiseApplied

theorem disk_pointwise_of_formulas (lambda : ℝ)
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
    (phi : Core)
    (F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V)
    (hF : ∀ z : RegularDistribution1545.B, phi.val (Input1UpperGraphGeometry1547.graph z) =
      Input1UpperGraphGeometry1547.height z.val • F z.val)
    (hFs : ∀ i : RegularDistribution1545.I,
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
        Input1UpperGraphGeometry1547.pullback
          (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z j -
      lambda ^ 2 * F z j := by
  rw [Input1DiskFormula047.disk_formula lambda F hFs z hz j, hCP2 phi z hz j]
  have hopen : IsOpen RegularDistribution1545.B := isOpen_lt continuous_norm continuous_const
  have value (x : RegularDistribution1545.E) (hx : x ∈ RegularDistribution1545.B) (t : RegularDistribution1545.I) :
      Input1UpperGraphGeometry1547.pullback phi.val x t = Input1ActualSmooth1565.height x * F x t := by
    rw [Input1DiskSquareTransfer1579.pullback_of_lift phi F hF x hx]
    rfl
  have germ (x : RegularDistribution1545.E) (hx : x ∈ RegularDistribution1545.B) (t : RegularDistribution1545.I) :
      (fun y => Input1UpperGraphGeometry1547.pullback phi.val y t) =ᶠ[nhds x]
      (fun y => Input1ActualSmooth1565.height y * F y t) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact value y hy t
  have first (x : RegularDistribution1545.E) (hx : x ∈ RegularDistribution1545.B)
      (t : RegularDistribution1545.I) := (germ x hx t).fderiv_eq (𝕜 := ℝ)
  have second (l : Fin 3) :
      (fun y => fderiv ℝ (fun y' => Input1UpperGraphGeometry1547.pullback phi.val y' j) y
        (Input1ChartLaplacian1570.V y l)) =ᶠ[nhds z]
      (fun y => fderiv ℝ (fun y' => Input1ActualSmooth1565.height y' * F y' j) y
        (Input1ChartLaplacian1570.V y l)) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    rw [first y hy j]
  have second' (l : Fin 3) := (second l).fderiv_eq (𝕜 := ℝ)
  simp_rw [second', first z hz, value z hz]

end Input1DiskPointwiseApplied
