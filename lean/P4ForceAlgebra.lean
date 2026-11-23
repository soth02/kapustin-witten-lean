import P4EnergyAlgebra

noncomputable section
namespace KWP4ForceAbsorption
open KWP4Truncation KWWeakClifford

theorem three_summands_sq (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*x^2+3*y^2+3*z^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

theorem force_norm_sq (κ M T : ℝ) (u : E) (F : EuclideanRows)
    (hF : ‖F‖ ≤ κ*‖u‖^2 + M*‖u‖ + T) :
    ‖F‖^2 ≤ 3*κ^2*‖u‖^4 + 3*M^2*‖u‖^2 + 3*T^2 := by
  have hs := (sq_le_sq₀ (norm_nonneg F) ((norm_nonneg F).trans hF)).2 hF
  have ht := three_summands_sq (κ*‖u‖^2) (M*‖u‖) T
  nlinarith

/-- The quartic coefficient acts on the same u as the scalar Sobolev test. -/
theorem truncated_force_pointwise (L : ℝ) (hL : 0 < L) (κ M T η : ℝ)
    (u : E) (F : EuclideanRows)
    (hF : ‖F‖ ≤ κ*‖u‖^2 + M*‖u‖ + T) :
    η^2*theta L u*‖F‖^2 ≤
      3*κ^2*‖u‖^2*(η*H L u)^2 + 3*M^2*η^2*‖u‖^4 + 3*T^2*η^2*‖u‖^2 := by
  have hb := mul_le_mul_of_nonneg_left (force_norm_sq κ M T u F hF)
    (mul_nonneg (sq_nonneg η) (theta_nonneg L u))
  have hh := congrArg (fun q : ℝ => 3*κ^2*η^2*‖u‖^2*q) (H_sq L hL u)
  have hm := mul_le_mul_of_nonneg_left (theta_le_norm_sq L hL u)
    (by positivity : 0 ≤ 3*M^2*η^2*‖u‖^2)
  have ht := mul_le_mul_of_nonneg_left (theta_le_norm_sq L hL u)
    (by positivity : 0 ≤ 3*T^2*η^2)
  dsimp only at hh
  ring_nf at hb hh hm ht ⊢
  linarith only [hb, hh, hm, ht]

end KWP4ForceAbsorption
