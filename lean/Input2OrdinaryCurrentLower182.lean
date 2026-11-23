import Input2OrdinaryModelCurrent141
set_option autoImplicit false
open KWSeamm280 KWSzaHtail258
open scoped InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryCurrentLower182
theorem current_lower_of_remainder
  (y eps : ℝ) (hy : 0 < y) (heps : 0 ≤ eps)
  (w v r : CValue) (hr : ‖r‖ ≤ (eps / y) * ‖w‖) :
  (2 - 2 * eps) * (‖w‖ ^ 2 / y) - 2 * ‖v‖ * ‖w‖ ≤
    (2 / y) * (‖w‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖Input2OrdinaryModelPolynomial141.alphaC
        (Input2OrdinaryModelPolynomial141.alphaC w) - w‖ ^ 2) +
      2 * (⟪Input2OrdinaryModelCurrent141.betaC
        (-(KWPairPrincipal314.principal 2 (v - r))), w⟫_ℂ).re := by
  let u : CValue :=
    Input2OrdinaryModelCurrent141.betaC (-(KWPairPrincipal314.principal 2 (v - r)))
  have hnorm : ‖u‖ = ‖v - r‖ :=
    Input2OrdinaryModelCurrent141.beta_neg_G2_norm (v - r)
  have hcs0 : (⟪u, -w⟫_ℂ).re ≤ ‖u‖ * ‖-w‖ :=
    re_inner_le_norm (𝕜 := ℂ) u (-w)
  rw [inner_neg_right, Complex.neg_re, norm_neg] at hcs0
  have htri : ‖v - r‖ ≤ ‖v‖ + ‖r‖ := norm_sub_le v r
  have hvr : ‖u‖ ≤ ‖v‖ + (eps / y) * ‖w‖ := by linarith
  have hmul : ‖u‖ * ‖w‖ ≤ (‖v‖ + (eps / y) * ‖w‖) * ‖w‖ :=
    mul_le_mul_of_nonneg_right hvr (norm_nonneg w)
  have hsq :
      0 ≤ (2 / y) * (((1 : ℝ) / 9) *
        ‖Input2OrdinaryModelPolynomial141.alphaC
          (Input2OrdinaryModelPolynomial141.alphaC w) - w‖ ^ 2) := by
    positivity
  have hid1 : (‖v‖ + (eps / y) * ‖w‖) * ‖w‖ = ‖v‖ * ‖w‖ + eps * (‖w‖ ^ 2 / y) := by
    ring
  have hid2 :
      (2 / y) * (‖w‖ ^ 2 + ((1 : ℝ) / 9) *
        ‖Input2OrdinaryModelPolynomial141.alphaC
          (Input2OrdinaryModelPolynomial141.alphaC w) - w‖ ^ 2) =
      2 * (‖w‖ ^ 2 / y) + (2 / y) * (((1 : ℝ) / 9) *
        ‖Input2OrdinaryModelPolynomial141.alphaC
          (Input2OrdinaryModelPolynomial141.alphaC w) - w‖ ^ 2) := by
    ring
  have hid3 :
      (2 - 2 * eps) * (‖w‖ ^ 2 / y) = 2 * (‖w‖ ^ 2 / y) - 2 * (eps * (‖w‖ ^ 2 / y)) := by
    ring
  change (2 - 2 * eps) * (‖w‖ ^ 2 / y) - 2 * ‖v‖ * ‖w‖ ≤
    (2 / y) * (‖w‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖Input2OrdinaryModelPolynomial141.alphaC
        (Input2OrdinaryModelPolynomial141.alphaC w) - w‖ ^ 2) +
      2 * (⟪u, w⟫_ℂ).re
  linarith
end Input2OrdinaryCurrentLower182
