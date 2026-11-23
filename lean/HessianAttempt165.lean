import KernelDerivative165

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace PoissonInterior165

theorem jet2_diagonal_attempt (x w v : E) (hne : x ≠ w) :
    jet2 x w v v = (1 / (4 * Real.pi)) *
      (-2 * ‖v‖ ^ 2 / ‖x - w‖ ^ 3 +
       12 * (innerSL ℝ x v) * (innerSL ℝ (x - w) v) / ‖x - w‖ ^ 5 -
       3 * (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 / ‖x - w‖ ^ 5 +
       15 * (1 - ‖x‖ ^ 2) * (innerSL ℝ (x - w) v) ^ 2 / ‖x - w‖ ^ 7) := by
  have hn : ‖x - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hv : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hi : HasFDerivAt (fun z : E => innerSL ℝ z) (innerSL ℝ : E →L[ℝ] D1) x :=
    (innerSL ℝ : E →L[ℝ] D1).hasFDerivAt
  have hu : HasFDerivAt (fun z : E => innerSL ℝ (z - w)) (innerSL ℝ : E →L[ℝ] D1) x := by
    simpa only [ContinuousLinearMap.comp_id] using
      (innerSL ℝ : E →L[ℝ] D1).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const w)
  have hnum := (hasFDerivAt_const (1 : ℝ) x).sub ((hasFDerivAt_id x).norm_sq)
  simp only [id_eq] at hnum
  have h3 := (inverse_norm_pow_hasFDerivAt x w hne 3).const_smul (-2 : ℝ)
  have h5 := (hnum.mul (inverse_norm_pow_hasFDerivAt x w hne 5)).const_smul (-3 : ℝ)
  have hd := ((h3.smul hi).add (h5.smul hu)).const_smul (1 / (4 * Real.pi))
  have heq : (fun z : E => jet1 z w) =ᶠ[𝓝 x]
      (fun z : E => (1 / (4 * Real.pi)) •
        (((-2 : ℝ) • (‖z - w‖ ^ 3)⁻¹) • innerSL ℝ z +
         ((-3 : ℝ) • ((1 - ‖z‖ ^ 2) * (‖z - w‖ ^ 5)⁻¹)) • innerSL ℝ (z - w))) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_assoc] using jet1_formula z w hz
  have hj := (hd.congr_of_eventuallyEq heq).fderiv
  change (fderiv ℝ (fun z => jet1 z w) x) v v = _
  rw [hj]
  rw [hv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, two_smul]
  norm_num
  field_simp [hn, Real.pi_ne_zero]
  <;> ring

end PoissonInterior165
