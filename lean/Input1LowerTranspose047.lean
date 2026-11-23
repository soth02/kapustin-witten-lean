import Input1PrincipalFlux1572
set_option autoImplicit false
open scoped BigOperators
namespace Input1LowerTranspose047
open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565
open Input1WeightedDivergence1569

theorem divergence_balance (z : RegularDistribution1545.E) (hz : z ∈ RegularDistribution1545.B)
    (l : Fin 3) :
    (∑ b : Fin 2, fderiv ℝ (fun y => Input1ActualSmooth1565.v y l b) z
        (TransposeTest1562.basis b)) +
      2 * Input1ActualSmooth1565.graphVec z l =
    (Input1ActualSmooth1565.height z)⁻¹ *
      ∑ b : Fin 2, Input1ActualSmooth1565.v z l b *
        fderiv ℝ Input1ActualSmooth1565.height z (TransposeTest1562.basis b) := by
  have hv (b : Fin 2) : DifferentiableAt ℝ (fun y => v y l b) z :=
    ((v_smooth l b).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hw := weighted_divergence z hz l
  simp only [Fin.sum_univ_two] at hw
  rw [fderiv_mul (density_diff z hz) (hv 0),
    fderiv_mul (density_diff z hz) (hv 1)] at hw
  simp only [
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    density_deriv z hz, density] at hw
  simp only [Fin.sum_univ_two, height_deriv z hz]
  have hn := ne_of_gt (height_positive z hz)
  field_simp [hn] at hw ⊢
  apply mul_right_cancel₀ hn
  linear_combination hw

theorem flux_deriv (F : E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : I, ContDiffOn ℝ 1 (fun y => F y i) B)
    (z : E) (hz : z ∈ B) (b : Fin 2) (i j : I) :
    fderiv ℝ (fun y => (∑ l : Fin 3, v y l b * H y l i j) * F y i) z (basis b) =
    ∑ l : Fin 3, (v z l b * H z l i j * fderiv ℝ (fun y => F y i) z (basis b) +
      (v z l b * dH b z l i j + H z l i j *
        fderiv ℝ (fun y => v y l b) z (basis b)) * F z i) := by
  have hv (l : Fin 3) := ((v_smooth l b).contDiffAt
    (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hh (l : Fin 3) := ((H_entry_smooth l i j).contDiffAt
    (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hf := ((hF i).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_mul (DifferentiableAt.sum (fun l _ => (hv l).mul (hh l))) hf,
    fderiv_sum (fun l _ => (hv l).mul (hh l))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rfl
  · apply Finset.sum_congr rfl
    intro l _
    rw [fderiv_mul (hv l) (hh l)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dH]
    ring

theorem scalar_balance (z : E) (hz : z ∈ B) (l : Fin 3)
    (a f : ℝ) (da df : Fin 2 → ℝ) :
    (2 * graphVec z l * a - ∑ b : Fin 2, v z l b * da b) * f +
      (∑ b : Fin 2, (v z l b * a * df b +
        (v z l b * da b + a * fderiv ℝ (fun y => v y l b) z (basis b)) * f)) =
    (height z)⁻¹ * (a * ∑ b : Fin 2, v z l b *
      (height z * df b + f * fderiv ℝ height z (basis b))) := by
  have hb := divergence_balance z hz l
  have hn := ne_of_gt (height_positive z hz)
  simp only [Fin.sum_univ_two] at hb ⊢
  field_simp [hn] at hb ⊢
  linear_combination a * f * hb

theorem lower_transpose (F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : RegularDistribution1545.I,
      ContDiffOn ℝ 1 (fun y => F y i) RegularDistribution1545.B)
    (z : RegularDistribution1545.E) (hz : z ∈ RegularDistribution1545.B)
    (j : RegularDistribution1545.I) :
    (∑ i : RegularDistribution1545.I,
        (Input1ActualSmooth1565.Z z i j +
          ∑ l : Fin 3, 2 * Input1ActualSmooth1565.graphVec z l *
            Input1ActualSmooth1565.H z l i j -
          ∑ l : Fin 3, ∑ b : Fin 2, Input1ActualSmooth1565.v z l b *
            Input1ActualSmooth1565.dH b z l i j) * F z i) +
      ∑ b : Fin 2, ∑ i : RegularDistribution1545.I,
        fderiv ℝ (fun y => (∑ l : Fin 3, Input1ActualSmooth1565.v y l b *
          Input1ActualSmooth1565.H y l i j) * F y i) z (TransposeTest1562.basis b) =
    (Input1ActualSmooth1565.height z)⁻¹ *
      ((∑ l : Fin 3, ∑ i : RegularDistribution1545.I,
          Input1ActualSmooth1565.Bfirst (Input1ActualSmooth1565.graphVec z) l j i *
            ∑ b : Fin 2, Input1ActualSmooth1565.v z l b *
              fderiv ℝ (fun y => Input1ActualSmooth1565.height y * F y i) z
                (TransposeTest1562.basis b)) +
        ∑ i : RegularDistribution1545.I,
          Input1ActualSmooth1565.Bzero (Input1ActualSmooth1565.graphVec z) j i *
            (Input1ActualSmooth1565.height z * F z i)) := by
  have hf (i : I) := ((hF i).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hp (i : I) (b : Fin 2) :
      fderiv ℝ (fun y => height y * F y i) z (basis b) =
        height z * fderiv ℝ (fun y => F y i) z (basis b) +
          F z i * fderiv ℝ height z (basis b) := by
    rw [fderiv_mul (height_diff z hz) (hf i)]
    rfl
  simp only [flux_deriv F hF z hz, hp]
  rw [Finset.sum_comm (f := fun (b : Fin 2) (i : I) => _),
    Finset.sum_comm (f := fun (l : Fin 3) (i : I) => _)]
  simp only [H, Z, Matrix.transpose_apply] at *
  -- Merge the outer field-coordinate sums; each remaining identity is scalar.
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs (l : Fin 3) := scalar_balance z hz l (H z l i j) (F z i)
    (fun b => dH b z l i j) (fun b => fderiv ℝ (fun y => F y i) z (basis b))
  have hn := ne_of_gt (height_positive z hz)
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, H, Matrix.transpose_apply] at hs ⊢
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  field_simp [hn] at hs0 hs1 hs2 ⊢
  linear_combination hs0 + hs1 + hs2

end Input1LowerTranspose047
