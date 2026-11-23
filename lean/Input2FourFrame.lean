import Input2MeridianRowAction
set_option autoImplicit false
noncomputable section
open KWSzaHtail258
namespace Input2ConeComparison

def fourCLM : Four →L[ℂ] CValue :=
  ∑ j : Fin 4, (EuclideanSpace.proj j).smulRight (fourEmbed (EuclideanSpace.single j 1))

theorem fourCLM_apply (x : Four) : fourCLM x = fourEmbed x := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [fourCLM,Fin.sum_univ_four,fourEmbed,fourRows,pack,EuclideanSpace.single_apply] <;> ring

theorem four_norm (x : Four) : ‖fourEmbed x‖^2 = 4*‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp [fourEmbed,pack,fourRows,Fintype.sum_prod_type,Fin.sum_univ_eight,Fin.sum_univ_three,
    Fin.sum_univ_four,norm_mul,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem four_deriv {ψ : ℝ → Four} {b : ℝ} (hψ : DifferentiableAt ℝ ψ b) :
    deriv (fourEmbed ∘ ψ) b = fourEmbed (deriv ψ b) := by
  have he : fourEmbed = fourCLM := funext (fun x => (fourCLM_apply x).symm)
  rw [he]
  exact ((fourCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b hψ.hasDerivAt).deriv

end Input2ConeComparison
#print axioms Input2ConeComparison.four_norm
