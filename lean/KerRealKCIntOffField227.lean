import KerRealKCIntOffCone223

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntOffField227
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation

theorem kci_off_field227 (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hW : WeightBound d.a M weight) (b m : SpatialPoint → PairValue)
    (hoff : ∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
      m z = muQuotient d b z)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hp : (z 2) ^ 2 ≤ (z 0 - d.a) ^ 2 + (z 1) ^ 2)
    (hm : (z 2) ^ 2 ≤ (z 0 + d.a) ^ 2 + (z 1) ^ 2) :
    ‖weight z • m z‖ ^ 2 / (z 2) ^ 4 ≤
      2 * Real.exp (2 * M) * ‖heightDivide 1 b z‖ ^ 2 := by
  have hy : 0 < z 2 := hz
  have hR : (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 := by
    rw [KerRealKCIntOffCone223.product_identity]
    exact ne_of_gt (mul_pos (lt_of_lt_of_le (sq_pos_of_pos hy) hp)
      (lt_of_lt_of_le (sq_pos_of_pos hy) hm))
  rw [hoff z hz hR]
  have h := KerRealKCIntOffCone223.kci_off_cone223 d M 1 (by norm_num)
    weight hW b z hz (by simpa only [one_pow, one_mul] using hp)
      (by simpa only [one_pow, one_mul] using hm)
  convert h using 1 <;> ring_nf at * <;> simpa using h

end KerRealKCIntOffField227
