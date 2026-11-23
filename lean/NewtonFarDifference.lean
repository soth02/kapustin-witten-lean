import NewtonKernelThird
import ScalarHessianConsumerIBP

/-! An actual kernel-difference bound on a segment separated from the pole.
The coordinate norm is the original Pi norm; its derivative factor is3. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonFarDifference
open KWA3ScalarRescaleDefs KWScalarHessianConsumer
open KWNewtonKernel (newton newton_smooth actual_third_bound)
open KWA3ScalarFirstJetLipschitz Set Metric
open scoped ContDiff

theorem norm_lower_half_ball (y q : Spatial) (hq : q∈closedBall y (‖y‖/2)) :
    ‖y‖/2≤‖q‖ := by
  have hd : ‖q-y‖≤‖y‖/2 := hq
  have ht := norm_add_le q (y-q)
  rw [add_sub_cancel,norm_sub_rev] at ht
  linarith

theorem hessian_far_difference (epsilon : ℝ) (he : epsilon≠0)
    (x y : Spatial) (hy : y≠0) (hxy : ‖x-y‖≤‖y‖/2) (i j : Fin 3) :
    |hessian (newton epsilon) x i j-hessian (newton epsilon) y i j|≤
      1152*‖x-y‖*‖y‖^(-4:ℝ) := by
  have hn : 0<‖y‖ := norm_pos_iff.mpr hy
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z=>hessian (newton epsilon) z i j) :=
    derivative_smooth _ (derivative_smooth _ (newton_smooth epsilon he) i) j
  have hb (q : Spatial) (hq : q∈closedBall y (‖y‖/2)) (k : Fin 3) :
      |fderiv ℝ (fun z=>hessian (newton epsilon) z i j) q (Pi.single k 1)|≤
        384*‖y‖^(-4:ℝ) := by
    have hqnorm := norm_lower_half_ball y q hq
    have hqpos : 0<‖q‖ := by linarith
    rw [←spatialDeriv_eq_fderiv (hf.differentiable (by simp) q) k]
    have ht := actual_third_bound epsilon q (norm_pos_iff.mp hqpos) i j k
    have hp := Real.rpow_le_rpow_of_exponent_nonpos (by linarith : 0<‖y‖/2) hqnorm
      (by norm_num : (-4:ℝ)≤0)
    have heq : (‖y‖/2)^(-4:ℝ)=16*‖y‖^(-4:ℝ) := by
      rw [Real.div_rpow (norm_nonneg y) (by norm_num)]
      norm_num
      ring
    rw [heq] at hp
    linarith
  have hm := lipschitz_of_basis_derivatives (closedBall y (‖y‖/2)) (convex_closedBall y _)
    (fun z=>hessian (newton epsilon) z i j) (384*‖y‖^(-4:ℝ)) (by positivity)
    (fun q _=>hf.differentiable (by simp) q) hb x hxy y (mem_closedBall_self (by positivity))
  simpa only [dist_eq_norm] using (show
    |hessian (newton epsilon) x i j-hessian (newton epsilon) y i j|≤
      1152*dist x y*‖y‖^(-4:ℝ) from by nlinarith [hm])

end KWNewtonFarDifference
