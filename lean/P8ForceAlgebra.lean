import P8EnergyAlgebra
import P4ForceAlgebra

noncomputable section
namespace KWP8ForceAbsorption
open KWP8Truncation KWWeakClifford

/-- The same-field quartic force coefficient still uses L4 absorption.
The p=8 truncation changes only the remaining eighth and sixth moments. -/
theorem truncated_force_pointwise (L : ℝ) (hL : 0 < L) (κ M T η : ℝ)
    (u : E) (F : EuclideanRows)
    (hF : ‖F‖ ≤ κ*‖u‖^2 + M*‖u‖ + T) :
    η^2*theta L u*‖F‖^2 ≤
      3*κ^2*‖u‖^2*(η*H L u)^2 + 3*M^2*η^2*‖u‖^8 + 3*T^2*η^2*‖u‖^6 := by
  have hb := mul_le_mul_of_nonneg_left (KWP4ForceAbsorption.force_norm_sq κ M T u F hF)
    (mul_nonneg (sq_nonneg η) (theta_nonneg L u))
  have hh := congrArg (fun q : ℝ => 3*κ^2*η^2*‖u‖^2*q) (H_sq L hL u)
  have hm := mul_le_mul_of_nonneg_left (theta_le_norm_six L hL u)
    (by positivity : 0 ≤ 3*M^2*η^2*‖u‖^2)
  have ht := mul_le_mul_of_nonneg_left (theta_le_norm_six L hL u)
    (by positivity : 0 ≤ 3*T^2*η^2)
  dsimp only at hh
  ring_nf at hb hh hm ht ⊢
  linarith only [hb, hh, hm, ht]

end KWP8ForceAbsorption
