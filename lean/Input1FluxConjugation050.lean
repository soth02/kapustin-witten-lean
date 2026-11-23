import Input1PrincipalFlux1572
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators
namespace Input1FluxConjugation050
open RegularDistribution1545
open Input1ActualSmooth1565 (height height_positive)
open Input1ChartLaplacian1570 (D)

theorem D_mul (f g : E → ℝ) (y : E)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (c : Fin 2) :
    D c (fun z => f z * g z) y = f y * D c g y + g y * D c f y := by
  unfold D
  rw [fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem flux_conjugation (f : RegularDistribution1545.E → ℝ) (y : RegularDistribution1545.E)
    (hy : y ∈ RegularDistribution1545.B) (hf : DifferentiableAt ℝ f y) (b : Fin 2) :
    Input1WeightedDivergence1569.density y *
        ∑ c : Fin 2, Input1PrincipalFlux1572.A y b c *
          Input1ChartLaplacian1570.D c
            (fun y' : RegularDistribution1545.E => Input1ActualSmooth1565.height y' * f y') y =
      (∑ c : Fin 2, Input1ChartLaplacian1570.D c
          (fun y' : RegularDistribution1545.E => Input1PrincipalFlux1572.A y' b c * f y') y) +
        2 * y b * f y := by
  have hn := ne_of_gt (height_positive y hy)
  have hs := Input1WeightedDivergence1569.height_sq y hy
  have hh (c : Fin 2) : D c height y = -y c / height y :=
    Input1WeightedDivergence1569.height_deriv y hy c
  have ha (c : Fin 2) : D c (fun z => Input1PrincipalFlux1572.A z b c) y =
      -((if b = c then 1 else 0)*y c + y b*(if c = c then 1 else 0)) :=
    Input1PrincipalFlux1572.A_deriv y b c c
  simp only [Fin.sum_univ_two,
    D_mul height f y (Input1WeightedDivergence1569.height_diff y hy) hf,
    D_mul (fun z => Input1PrincipalFlux1572.A z b 0) f y
      (Input1PrincipalFlux1572.A_diff y b 0) hf,
    D_mul (fun z => Input1PrincipalFlux1572.A z b 1) f y
      (Input1PrincipalFlux1572.A_diff y b 1) hf, hh, ha]
  fin_cases b <;> simp [Input1PrincipalFlux1572.A, Input1WeightedDivergence1569.density]
  all_goals field_simp [hn]
  · linear_combination (y 0 * f y) * hs
  · linear_combination (y 1 * f y * height y) * hs
end Input1FluxConjugation050
