import P4TruncationDefs

noncomputable section
namespace KWP4Truncation
open scoped Topology InnerProductSpace

/-- The derivative is computed from the literal rational weight. -/
theorem theta_hasFDerivAt (L : ℝ) (hL : 0 < L) (z : E) :
    HasFDerivAt (theta L) (dTheta L z) z := by
  have hq := (denom_pos L hL z).ne'
  have hd := ((hasDerivAt_id (‖z‖^2)).const_mul (L^2)).div
    ((hasDerivAt_id (‖z‖^2)).const_add (L^2)) hq
  have hc := hd.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  convert hc using 1
  ext v
  simp [dTheta, radial]
  field_simp
  ring

theorem G_hasFDerivAt (L : ℝ) (hL : 0 < L) (z : E) :
    HasFDerivAt (G L) (dG L z) z :=
  (theta_hasFDerivAt L hL z).smul (hasFDerivAt_id z)

theorem H_hasFDerivAt (L : ℝ) (hL : 0 < L) (z : E) :
    HasFDerivAt (H L) (dH L z) z := by
  have hq := (denom_pos L hL z).ne'
  have hs := (Real.sqrt_pos.2 (denom_pos L hL z)).ne'
  have hsq := Real.sq_sqrt (denom_pos L hL z).le
  have hd := ((hasDerivAt_id (‖z‖^2)).const_mul L).div
    (((hasDerivAt_id (‖z‖^2)).const_add (L^2)).sqrt hq) hs
  have hc := hd.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  convert hc using 1
  ext v
  simp [dH]
  field_simp
  linear_combination (-2 * L * (∑ i, v i * z i) * Real.sqrt (L^2 + ‖z‖^2) *
    (2 * L^2 + ‖z‖^2 + 2 * Real.sqrt (L^2 + ‖z‖^2)^2)) * hsq

theorem fderiv_G (L : ℝ) (hL : 0 < L) (z : E) :
    fderiv ℝ (G L) z = dG L z := (G_hasFDerivAt L hL z).fderiv

theorem fderiv_H (L : ℝ) (hL : 0 < L) (z : E) :
    fderiv ℝ (H L) z = dH L z := (H_hasFDerivAt L hL z).fderiv

end KWP4Truncation
