import KernelDerivativeBounds
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KWKernelDifferencePointwise
open KWTargetPerturbation KWDiracKernel KWKernelPointwise KWKernelDerivativeBounds Set Metric
open KWStaticKWDerivatives (coordDeriv)

theorem rpow_neg_four (a : ℝ) (ha : 0≤a) :
    a^(-4:ℝ)=(a^(4:ℕ))⁻¹ := by
  rw [Real.rpow_neg ha]
  exact congrArg Inv.inv (Real.rpow_natCast a 4)

theorem half_ball_norm_lower (x q : Point)
    (hq : q∈closedBall x (‖x‖/2)) : ‖x‖/2≤‖q‖ := by
  have hm : ‖x-q‖≤‖x‖/2 := by
    simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hq
  linarith [norm_sub_norm_le x q]

/-- Points separated by at most half the distance to the pole lie in one
convex region where the actual derivative has a uniform bound. This is the
pointwise far-region estimate, before any integral argument. -/
theorem far_kernel_difference (epsilon : ℝ) (x y : Point) (hx : x≠0)
    (hxy : ‖x-y‖≤‖x‖/2) (r c : Fin 8) :
    |kernel epsilon x r c-kernel epsilon y r c|≤
      1088*‖x‖^(-4:ℝ)*‖x-y‖ := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hzero (q : Point) (hq : q∈closedBall x (‖x‖/2)) : q≠0 := by
    have hlow := half_ball_norm_lower x q hq
    exact norm_pos_iff.mp (by linarith)
  have hdiff : ∀q∈closedBall x (‖x‖/2),
      DifferentiableAt ℝ (fun z=>kernel epsilon z r c) q :=
    fun q hq=>kernel_differentiable_off_origin epsilon q (hzero q hq) r c
  have hbound : ∀q∈closedBall x (‖x‖/2),
      ‖fderiv ℝ (fun z=>kernel epsilon z r c) q‖≤1088*‖x‖^(-4:ℝ) := by
    intro q hq
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0<‖x‖/2)
      (half_ball_norm_lower x q hq) (by norm_num : (-4:ℝ)≤0)
    have he : (‖x‖/2)^(-4:ℝ)=16*‖x‖^(-4:ℝ) := by
      rw [rpow_neg_four _ (by positivity),rpow_neg_four _ (norm_nonneg x)]
      field_simp [hn.ne']
      ring
    rw [he] at hpow
    have h := kernel_fderiv_bound epsilon q (hzero q hq) r c
    nlinarith
  have hxc : x∈closedBall x (‖x‖/2) := mem_closedBall_self (by positivity)
  have hyc : y∈closedBall x (‖x‖/2) := by
    simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hxy
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall x (‖x‖/2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hyc hxc

/-- The unregularized kernel has a genuinely nonzero radial derivative;
the negative sign and factor three are fixed by the actual denominator. -/
theorem radial_derivative_control :
    coordDeriv (fun z=>kernel 0 z 1 0) (![1,0,0,0]:Point) 0 = (-3:ℝ) := by
  have hq : denominator 0 (![1,0,0,0]:Point)≠0 := by
    norm_num [denominator,Fin.sum_univ_succ]
  rw [kernel_partial 0 _ hq]
  norm_num [denominator,numerator,KWPrincipalSymbol.symbol,KWPrincipalSymbol.symbolInt,
    Fin.sum_univ_succ,Matrix.map_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

end KWKernelDifferencePointwise
