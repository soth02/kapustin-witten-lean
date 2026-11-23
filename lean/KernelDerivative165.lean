import Regularity165

set_option autoImplicit false
noncomputable section

namespace PoissonInterior165

theorem norm_sub_hasFDerivAt (x w : E) (hne : x ≠ w) :
    HasFDerivAt (fun z : E => ‖z - w‖)
      ((1 / ‖x - w‖) • innerSL ℝ (x - w)) x := by
  have hu : HasFDerivAt (fun z : E => z - w) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const w
  have hq := hu.norm_sq
  have hh := hq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  simp only [Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id, smul_smul] at hh
  simp only [two_smul, smul_add, ← add_smul] at hh
  have heq : 1 / (2 * ‖x - w‖) + 1 / (2 * ‖x - w‖) = 1 / ‖x - w‖ := by ring
  rw [heq] at hh
  exact hh

theorem inverse_norm_pow_hasFDerivAt (x w : E) (hne : x ≠ w) (n : ℕ) :
    HasFDerivAt (fun z : E => (‖z - w‖ ^ n)⁻¹)
      ((-((n : ℝ) * ‖x - w‖ ^ (n - 1)) / (‖x - w‖ ^ n) ^ 2 / ‖x - w‖) •
        innerSL ℝ (x - w)) x := by
  have hn : ‖x - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs := ((hasDerivAt_id ‖x - w‖).pow n).inv (pow_ne_zero n hn)
  have hc := hs.comp_hasFDerivAt x (norm_sub_hasFDerivAt x w hne)
  simpa only [Function.comp_def, id_eq, smul_smul, mul_one, one_mul, div_eq_mul_inv] using hc

theorem jet1_formula (x w : E) (hne : x ≠ w) :
    jet1 x w = (1 / (4 * Real.pi)) •
      ((-2 / ‖x - w‖ ^ 3) • innerSL ℝ x +
       (-3 * (1 - ‖x‖ ^ 2) / ‖x - w‖ ^ 5) • innerSL ℝ (x - w)) := by
  have hn : ‖x - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hnum := (hasFDerivAt_const (1 : ℝ) x).sub ((hasFDerivAt_id x).norm_sq)
  simp only [id_eq] at hnum
  have hp := inverse_norm_pow_hasFDerivAt x w hne 3
  have hd := (hnum.mul hp).const_smul (1 / (4 * Real.pi))
  have hfun : (fun z : E => (1 / (4 * Real.pi)) •
      ((1 - ‖z‖ ^ 2) * (‖z - w‖ ^ 3)⁻¹)) = (fun z => kernel z w) := by
    funext z
    simp only [kernel, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfun] at hd
  change fderiv ℝ (fun z => kernel z w) x = _
  rw [hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.comp_id, smul_eq_mul]
  norm_num
  field_simp [hn]
  <;> ring <;> simp

end PoissonInterior165
