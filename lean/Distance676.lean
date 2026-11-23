import Leaves659
set_option autoImplicit false
noncomputable section
namespace KWHBar676
open KWTargetApproximation KWScalarEnd124

/-- Literal distance-product comparison, valid also on the planar face. -/
theorem distance_comparison (d : Data) (p : KWTargetPerturbation.Point)
    (ha : 0 ≤ d.a) (hr : d.a ≤ rad (p 1) (p 2) (p 3)) :
    rad (p 1) (p 2) (p 3) ^ 2 - d.a ^ 2 ≤ distanceProduct d p ∧
    distanceProduct d p ≤ rad (p 1) (p 2) (p 3) ^ 2 + d.a ^ 2 := by
  let r := rad (p 1) (p 2) (p 3)
  let u := distance d 0 p
  let v := distance d 1 p
  have hr0 : 0 ≤ r := rad_nonneg _ _ _
  have hr2 : r ^ 2 = (p 1)^2 + (p 2)^2 + (p 3)^2 := rad_sq _ _ _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u^2 = (p 1-d.a)^2 + (p 2)^2 + (p 3)^2 := by
    dsimp [u, distance, center]
    exact Real.sq_sqrt (by positivity)
  have hv2 : v^2 = (p 1+d.a)^2 + (p 2)^2 + (p 3)^2 := by
    dsimp [v, distance, center]
    simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, sub_neg_eq_add]
    exact Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ u*v := mul_nonneg hu0 hv0
  have hp2 : (u*v)^2 = (r^2+d.a^2)^2 - 4*d.a^2*(p 1)^2 := by
    rw [mul_pow, hu2, hv2, hr2]
    ring
  have hl0 : 0 ≤ r^2-d.a^2 := by dsimp [r] at *; nlinarith
  have hlow : (r^2-d.a^2)^2 ≤ (u*v)^2 := by
    rw [hp2, hr2]
    nlinarith [mul_nonneg (sq_nonneg d.a) (sq_nonneg (p 2)),
      mul_nonneg (sq_nonneg d.a) (sq_nonneg (p 3))]
  have hupp : (u*v)^2 ≤ (r^2+d.a^2)^2 := by
    rw [hp2]
    nlinarith [mul_nonneg (sq_nonneg d.a) (sq_nonneg (p 1))]
  change r^2-d.a^2 ≤ u*v ∧ u*v ≤ r^2+d.a^2
  constructor <;> nlinarith [sq_nonneg r, sq_nonneg d.a]
end KWHBar676
