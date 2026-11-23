import Geometry917
set_option autoImplicit false
noncomputable section
namespace KerRealQuarterHeightGeometry988
open KWA3StaticSlices KerRealP7InteriorGradient915
open scoped BigOperators

/-- Sum-of-squares identity for the affine map `z ↦ c + r • z`. -/
theorem affine_sumSq988 (c z : SpatialPoint) (r : ℝ) :
    (∑ j : Fin 3, ((c + r • z) j - c j)^2) =
      r^2 * ∑ j : Fin 3, (z j - (0 : SpatialPoint) j)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

theorem quarter_ball_image988 (c : SpatialPoint) (hc : 0 < c 2) :
    (fun z : SpatialPoint => c + (c 2 / 4) • z) '' ball908 0 1 =
      ball908 c (c 2 / 4) := by
  have hr : 0 < c 2 / 4 := by positivity
  have hr2 : 0 < (c 2 / 4)^2 := by positivity
  ext q
  constructor
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    refine ⟨hr, ?_⟩
    rw [affine_sumSq988]
    calc (c 2 / 4)^2 * ∑ j : Fin 3, (z j - (0 : SpatialPoint) j)^2
        < (c 2 / 4)^2 * 1^2 := mul_lt_mul_of_pos_left hz hr2
      _ = (c 2 / 4)^2 := by ring
  · rintro ⟨-, hq⟩
    have hq' : q = c + (c 2 / 4) • ((c 2 / 4)⁻¹ • (q - c)) := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
    refine ⟨(c 2 / 4)⁻¹ • (q - c), ⟨one_pos, ?_⟩, hq'.symm⟩
    rw [hq', affine_sumSq988] at hq
    calc (∑ j : Fin 3, (((c 2 / 4)⁻¹ • (q - c)) j - (0 : SpatialPoint) j)^2)
        = ((c 2 / 4)^2)⁻¹ * ((c 2 / 4)^2 *
            ∑ j : Fin 3, (((c 2 / 4)⁻¹ • (q - c)) j - (0 : SpatialPoint) j)^2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr2.ne', one_mul]
      _ < ((c 2 / 4)^2)⁻¹ * (c 2 / 4)^2 := mul_lt_mul_of_pos_left hq (inv_pos.mpr hr2)
      _ = 1^2 := by rw [inv_mul_cancel₀ hr2.ne']; norm_num

theorem quarter_ball_height988 (c z : SpatialPoint) (hc : 0 < c 2)
    (hz : z ∈ ball908 c (c 2 / 4)) :
    3 * c 2 / 4 < z 2 ∧ z 2 < 5 * c 2 / 4 := by
  obtain ⟨-, hs⟩ := hz
  rw [Fin.sum_univ_three] at hs
  have h0 := sq_nonneg (z 0 - c 0)
  have h1 := sq_nonneg (z 1 - c 1)
  have h2 : (z 2 - c 2)^2 < (c 2 / 4)^2 := by linarith
  constructor
  · nlinarith [h2, hc]
  · nlinarith [h2, hc]

end KerRealQuarterHeightGeometry988
