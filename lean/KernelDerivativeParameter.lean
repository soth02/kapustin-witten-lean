import KernelDerivativeBounds

/-! The actual spatial derivative's dependence on the regularization
parameter gains two powers at infinity. No second spatial derivative is used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelDerivativeParameter
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel KWKernelPointwise
open KWStaticKWDerivatives (coordDeriv)

theorem inverse_square_gap (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    |1/a^2-1/b^2| ≤ 2*(a-b)/b^3 := by
  have ha : 0 < a := hb.trans_le hba
  have he : 1/a^2-1/b^2 = -(a-b)*(1/(a*b^2)+1/(a^2*b)) := by
    field_simp; ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by positivity)]
  calc
    _ ≤ (a-b)*(1/(b*b^2)+1/(b^2*b)) := by gcongr; exact sub_nonneg.mpr hba
    _ = _ := by field_simp; ring

theorem inverse_cube_gap (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    |1/a^3-1/b^3| ≤ 3*(a-b)/b^4 := by
  have ha : 0 < a := hb.trans_le hba
  have he : 1/a^3-1/b^3 = -(a-b)*(1/(a*b^3)+1/(a^2*b^2)+1/(a^3*b)) := by
    field_simp; ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by positivity)]
  calc
    _ ≤ (a-b)*(1/(b*b^3)+1/(b^2*b^2)+1/(b^3*b)) := by gcongr; exact sub_nonneg.mpr hba
    _ = _ := by field_simp; ring

theorem kernel_derivative_parameter_bound (epsilon : ℝ) (x : Point) (hx : x ≠ 0)
    (i : Fin 4) (r c : Fin 8) :
    |coordDeriv (fun z => kernel epsilon z r c) x i -
      coordDeriv (fun z => kernel 0 z r c) x i| ≤ 50*epsilon^2*‖x‖^(-6:ℝ) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he := denominator_pos_off_origin epsilon x hx
  have h0 := denominator_pos_off_origin 0 x hx
  have hd : denominator epsilon x - denominator 0 x = epsilon^2 := by simp [denominator]
  have hge : denominator 0 x ≤ denominator epsilon x := by linarith [sq_nonneg epsilon]
  have hb : ‖x‖^2 ≤ denominator 0 x := by
    simpa [denominator] using coordinate_norm_sq_le_sum x
  have h3 : ‖x‖^6 ≤ (denominator 0 x)^3 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖x‖) hb 3
  have h4 : ‖x‖^8 ≤ (denominator 0 x)^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖x‖) hb 4
  have hg2 := inverse_square_gap (denominator epsilon x) (denominator 0 x) h0 hge
  have hg3 := inverse_cube_gap (denominator epsilon x) (denominator 0 x) h0 hge
  rw [hd] at hg2 hg3
  have hnum : |4*x i*numerator x r c| ≤ 16*‖x‖^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    have hh := mul_le_mul (show |x i| ≤ ‖x‖ from norm_le_pi_norm x i)
      (numerator_bound x r c) (abs_nonneg _) (norm_nonneg x)
    nlinarith
  rw [kernel_partial epsilon x he.ne', kernel_partial 0 x h0.ne']
  have hid : (symbol i c r/(denominator epsilon x)^2 -
      4*x i*numerator x r c/(denominator epsilon x)^3) -
      (symbol i c r/(denominator 0 x)^2 - 4*x i*numerator x r c/(denominator 0 x)^3) =
      symbol i c r*(1/(denominator epsilon x)^2-1/(denominator 0 x)^2) -
      (4*x i*numerator x r c)*(1/(denominator epsilon x)^3-1/(denominator 0 x)^3) := by ring
  rw [hid]
  calc
    _ ≤ |symbol i c r| * |1/(denominator epsilon x)^2-1/(denominator 0 x)^2| +
      |4*x i*numerator x r c| * |1/(denominator epsilon x)^3-1/(denominator 0 x)^3| := by
        exact (abs_sub
          (symbol i c r*(1/(denominator epsilon x)^2-1/(denominator 0 x)^2))
          ((4*x i*numerator x r c)*(1/(denominator epsilon x)^3-1/(denominator 0 x)^3))).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1*(2*epsilon^2/(denominator 0 x)^3) +
      (16*‖x‖^2)*(3*epsilon^2/(denominator 0 x)^4) :=
      add_le_add (mul_le_mul (symbol_bound i c r) hg2 (abs_nonneg _) (by norm_num))
        (mul_le_mul hnum hg3 (abs_nonneg _) (by positivity))
    _ ≤ 1*(2*epsilon^2/‖x‖^6) + (16*‖x‖^2)*(3*epsilon^2/‖x‖^8) := by
      gcongr
    _ = _ := by
      have hp : ‖x‖^(-6:ℝ) = (‖x‖^(6:ℕ))⁻¹ := by
        rw [Real.rpow_neg hn.le]
        exact congrArg Inv.inv (Real.rpow_natCast ‖x‖ 6)
      rw [hp]
      field_simp
      ring

theorem kernel_fderiv_parameter_bound (epsilon : ℝ) (x : Point) (hx : x ≠ 0)
    (r c : Fin 8) :
    ‖fderiv ℝ (fun z => kernel epsilon z r c) x -
      fderiv ℝ (fun z => kernel 0 z r c) x‖ ≤ 200*epsilon^2*‖x‖^(-6:ℝ) := by
  have he := KWKernelDerivativeBounds.kernel_differentiable_off_origin epsilon x hx r c
  have h0 := KWKernelDerivativeBounds.kernel_differentiable_off_origin 0 x hx r c
  calc
    _ ≤ 4*(50*epsilon^2*‖x‖^(-6:ℝ)) :=
      KWKernelDerivativeBounds.scalar_linear_norm_four _ _ (by positivity) (by
        intro i
        rw [ContinuousLinearMap.sub_apply,
          ← KWKernelDerivativeBounds.coordinate_derivative_eq_fderiv he,
          ← KWKernelDerivativeBounds.coordinate_derivative_eq_fderiv h0]
        exact kernel_derivative_parameter_bound epsilon x hx i r c)
    _ = _ := by ring

open Filter
open scoped Topology

theorem kernel_derivative_tendsto_zero (x : Point) (hx : x ≠ 0)
    (i : Fin 4) (r c : Fin 8) :
    Tendsto (fun epsilon : ℝ => coordDeriv (fun z => kernel epsilon z r c) x i)
      (𝓝 0) (𝓝 (coordDeriv (fun z => kernel 0 z r c) x i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun epsilon : ℝ => 50*epsilon^2*‖x‖^(-6:ℝ)) := by fun_prop
  have ht : Tendsto (fun epsilon : ℝ => 50*epsilon^2*‖x‖^(-6:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro epsilon
  simpa only [Real.dist_eq] using kernel_derivative_parameter_bound epsilon x hx i r c

end KWKernelDerivativeParameter
