import Input1PrincipalFlux1572
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators ContDiff
namespace Input1DivergenceSplit050
open RegularDistribution1545 TransposeTest1562 Input1ChartLaplacian1570

theorem D2_neg (F : E → ℝ) (z : E) (b c : Fin 2) :
    D2 b c (fun y => -F y) z = -D2 b c F z := by
  simp [D2, D, fderiv_neg]

theorem D2_scale (F : E → ℝ) (hF : ContDiffOn ℝ 2 F B)
    (z : E) (hz : z ∈ B) (b c : Fin 2) (a : ℝ) :
    D2 b c (fun y => a * F y) z = a * D2 b c F z := by
  have he : (fun y => D c (fun x => a * F x) y) =ᶠ[nhds z]
      (fun y => a * D c F y) := by
    filter_upwards [B_open.mem_nhds hz] with y hy
    dsimp [D]
    rw [fderiv_const_mul ((hF.contDiffAt (B_open.mem_nhds hy)).differentiableAt (by norm_num))]
    simp
  unfold D2
  rw [he.fderiv_eq, fderiv_const_mul (Input1PrincipalFlux1572.D_diff F z
    (hF.contDiffAt (B_open.mem_nhds hz)) c)]
  simp

theorem flux_expand (f : E → ℝ) (hf : ContDiffOn ℝ 2 f B)
    (z : E) (hz : z ∈ B) (b : Fin 2) :
    fderiv ℝ (fun y : E => (∑ c : Fin 2, D c
      (fun x => Input1PrincipalFlux1572.A x b c * f x) y) + 2*y b*f y) z (basis b) =
    D2 b 0 (fun x => Input1PrincipalFlux1572.A x b 0 * f x) z +
    D2 b 1 (fun x => Input1PrincipalFlux1572.A x b 1 * f x) z +
    D b (fun y => 2*y b*f y) z := by
  have hA (c : Fin 2) : ContDiffAt ℝ (2 : ℕ∞)
      (fun x => Input1PrincipalFlux1572.A x b c * f x) z := by
    unfold Input1PrincipalFlux1572.A
    have hc (i : Fin 2) : ContDiffAt ℝ (2 : ℕ∞) (fun y : E => y i) z :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt
    exact (contDiffAt_const.sub ((hc b).mul (hc c))).mul
      (hf.contDiffAt (B_open.mem_nhds hz))
  have hq : DifferentiableAt ℝ (fun y : E => 2*y b*f y) z := by
    exact ((differentiableAt_const _).mul
      (EuclideanSpace.proj b : E →L[ℝ] ℝ).differentiableAt).mul
      ((hf.contDiffAt (B_open.mem_nhds hz)).differentiableAt (by norm_num))
  simp only [Fin.sum_univ_two]
  rw [fderiv_add ((Input1PrincipalFlux1572.D_diff _ z (hA 0) 0).add
    (Input1PrincipalFlux1572.D_diff _ z (hA 1) 1)) hq,
    fderiv_add (Input1PrincipalFlux1572.D_diff _ z (hA 0) 0)
      (Input1PrincipalFlux1572.D_diff _ z (hA 1) 1)]
  rfl

theorem divergence_split (f : RegularDistribution1545.E → ℝ)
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
    -(∑ b : Fin 2, fderiv ℝ (fun y : RegularDistribution1545.E =>
        (∑ c : Fin 2, Input1ChartLaplacian1570.D c
          (fun y' : RegularDistribution1545.E => Input1PrincipalFlux1572.A y' b c * f y') y) +
          2 * y b * f y) z (TransposeTest1562.basis b)) := by
  have hc (i : Fin 2) : ContDiffOn ℝ 2 (fun y : E => y i) B :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffOn
  have hp : ContDiffOn ℝ 2 (fun y : E => y 0*y 1*f y) B :=
    ((hc 0).mul (hc 1)).mul hf
  have hs := Input1PrincipalFlux1572.D2_symm _ z
    (hp.contDiffAt (B_open.mem_nhds hz))
  have hm := D2_scale _ hp z hz 0 1 2
  have e00 : (fun y : E => -(1-y 0^2)*f y) =
      (fun y => -(Input1PrincipalFlux1572.A y 0 0*f y)) := by
    funext y; simp [Input1PrincipalFlux1572.A]; ring
  have e11 : (fun y : E => -(1-y 1^2)*f y) =
      (fun y => -(Input1PrincipalFlux1572.A y 1 1*f y)) := by
    funext y; simp [Input1PrincipalFlux1572.A]; ring
  have em : (fun y : E => 2*y 0*y 1*f y) =
      (fun y => 2*(y 0*y 1*f y)) := by funext y; ring
  have e01 : (fun y : E => Input1PrincipalFlux1572.A y 0 1*f y) =
      (fun y => -(y 0*y 1*f y)) := by
    funext y
    simp only [Input1PrincipalFlux1572.A, Fin.isValue, Fin.reduceEq, ite_false]
    ring
  have e10 : (fun y : E => Input1PrincipalFlux1572.A y 1 0*f y) =
      (fun y => -(y 0*y 1*f y)) := by
    funext y
    simp only [Input1PrincipalFlux1572.A, Fin.isValue, Fin.reduceEq, ite_false]
    ring
  change D2 0 0 (fun y => -(1-y 0^2)*f y) z +
    D2 0 1 (fun y => 2*y 0*y 1*f y) z +
    D2 1 1 (fun y => -(1-y 1^2)*f y) z -
    D 0 (fun y => 2*y 0*f y) z - D 1 (fun y => 2*y 1*f y) z = _
  rw [Fin.sum_univ_two, flux_expand f hf z hz 0, flux_expand f hf z hz 1,
    e00, e11, em, e01, e10]
  rw [D2_neg, D2_neg, D2_neg, D2_neg, hm, hs]
  ring


end Input1DivergenceSplit050
