import Input1ChartLaplacian1570
import Input1WeightedDivergence1569
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ContDiff BigOperators
namespace Input1PrincipalFlux1572
open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565
open Input1ChartLaplacian1570
open Input1WeightedDivergence1569 (density density_diff density_deriv)

noncomputable def A (z : E) (b c : Fin 2) : ℝ :=
  (if b = c then 1 else 0) - z b * z c
noncomputable def K (z : E) (b c : Fin 2) : ℝ := density z * A z b c

theorem A_gram (z : E) (hz : z ∈ B) (b c : Fin 2) :
    A z b c = ∑ j : Fin 3, v z j b * v z j c := (gram z hz b c).symm

theorem A_diff (z : E) (b c : Fin 2) : DifferentiableAt ℝ (fun y => A y b c) z :=
  (differentiableAt_const _).sub
    ((EuclideanSpace.proj b : E →L[ℝ] ℝ).differentiableAt.mul
      (EuclideanSpace.proj c : E →L[ℝ] ℝ).differentiableAt)

theorem A_deriv (z : E) (b c d : Fin 2) :
    fderiv ℝ (fun y => A y b c) z (basis d) =
      -((if b = d then 1 else 0)*z c + z b*(if c = d then 1 else 0)) := by
  unfold A
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun y : E => y i) z :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).differentiableAt
  rw [fderiv_sub (differentiableAt_const _) ((hc b).mul (hc c)),
    fderiv_mul (hc b) (hc c)]
  simp [Input1WeightedDivergence1569.coord_deriv]
  ring

theorem K_diff (z : E) (hz : z ∈ B) (b c : Fin 2) :
    DifferentiableAt ℝ (fun y => K y b c) z := (density_diff z hz).mul (A_diff z b c)

theorem K_deriv (z : E) (hz : z ∈ B) (b c d : Fin 2) :
    fderiv ℝ (fun y => K y b c) z (basis d) =
      z d / height z ^ 3 * A z b c - density z *
        ((if b = d then 1 else 0)*z c + z b*(if c = d then 1 else 0)) := by
  unfold K
  rw [fderiv_mul (density_diff z hz) (A_diff z b c)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, density_deriv z hz, A_deriv]
  ring

theorem column_div (z : E) (hz : z ∈ B) (c : Fin 2) :
    (∑ b : Fin 2, fderiv ℝ (fun y => K y b c) z (basis b)) =
      -2 * density z * z c := by
  have hs := Input1WeightedDivergence1569.height_sq z hz
  have hn := ne_of_gt (height_positive z hz)
  simp only [Fin.sum_univ_two, K_deriv z hz]
  fin_cases c <;> simp [A, density]
  all_goals field_simp [hn]
  · linear_combination -(z 0 * height z ^ 2) * hs
  · linear_combination -(z 1 * height z ^ 2) * hs

theorem D_diff (F : E → ℝ) (z : E) (hf : ContDiffAt ℝ 2 F z) (c : Fin 2) :
    DifferentiableAt ℝ (fun y => D c F y) z := by
  exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

theorem D2_symm (F : E → ℝ) (z : E) (hf : ContDiffAt ℝ 2 F z) :
    D2 1 0 F z = D2 0 1 F z := by
  rw [D2_eq F z hf, D2_eq F z hf]
  exact (hf.isSymmSndFDerivAt (by norm_num)) (basis 1) (basis 0)

theorem flux_row (F : E → ℝ) (z : E) (hz : z ∈ B)
    (hf : ContDiffAt ℝ 2 F z) (b : Fin 2) :
    fderiv ℝ (fun y => density y * (∑ c : Fin 2, A y b c * D c F y)) z (basis b) =
      (fderiv ℝ (fun y => K y b 0) z (basis b))*D 0 F z +
      (fderiv ℝ (fun y => K y b 1) z (basis b))*D 1 F z +
      K z b 0 * D2 b 0 F z + K z b 1 * D2 b 1 F z := by
  have he : (fun y => density y * (∑ c : Fin 2, A y b c * D c F y)) =
      (fun y => K y b 0 * D 0 F y + K y b 1 * D 1 F y) := by
    funext y; simp only [Fin.sum_univ_two, K]; ring
  rw [he, fderiv_add ((K_diff z hz b 0).mul (D_diff F z hf 0))
    ((K_diff z hz b 1).mul (D_diff F z hf 1)),
    fderiv_mul (K_diff z hz b 0) (D_diff F z hf 0),
    fderiv_mul (K_diff z hz b 1) (D_diff F z hf 1)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, D2]
  ring

theorem scalar_principal_flux (F : E → ℝ) (hF : ContDiffOn ℝ 2 F B)
    (z : E) (hz : z ∈ B) :
    (∑ b : Fin 2, fderiv ℝ (fun y => density y *
      (∑ c : Fin 2, A y b c * D c F y)) z (basis b)) =
      density z * ((1-z 0^2)*D2 0 0 F z - 2*z 0*z 1*D2 0 1 F z +
        (1-z 1^2)*D2 1 1 F z - 2*z 0*D 0 F z - 2*z 1*D 1 F z) := by
  have hf := hF.contDiffAt (B_open.mem_nhds hz)
  have h0 := column_div z hz 0
  have h1 := column_div z hz 1
  simp only [Fin.sum_univ_two] at h0 h1
  rw [Fin.sum_univ_two, flux_row F z hz hf 0, flux_row F z hz hf 1]
  rw [D2_symm F z hf]
  simp only [K, A, Fin.isValue, Fin.reduceEq, ite_true, ite_false] at h0 h1 ⊢
  linear_combination (D 0 F z)*h0 + (D 1 F z)*h1
end Input1PrincipalFlux1572
