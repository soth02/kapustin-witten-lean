import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOddSixHbm221
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation

theorem quotient_inverse (d : Data) (b : SpatialPoint → PairValue)
    (z : SpatialPoint) (hR : (polyP d z)^2 + (polyQ z)^2 ≠ 0) :
    b z = Real.sqrt 2 • conjugateProduct d (muQuotient d b z) z := by
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext k
  fin_cases k <;> simp [conjugateProduct, muQuotient]
  all_goals field_simp
  all_goals ring

theorem divisor_strands (d : Data) (ha : 0 < d.a) (z : SpatialPoint)
    (hR : (polyP d z)^2 + (polyQ z)^2 = 0) :
    z = ![d.a, 0, z 2] ∨ z = ![-d.a, 0, z 2] := by
  have hP : polyP d z = 0 := by nlinarith [sq_nonneg (polyP d z), sq_nonneg (polyQ z)]
  have hQ : polyQ z = 0 := by nlinarith [sq_nonneg (polyP d z), sq_nonneg (polyQ z)]
  have h1 : z 1 = 0 := by
    dsimp [polyP] at hP
    dsimp [polyQ] at hQ
    rcases mul_eq_zero.mp hQ with h | h
    · have h0 : z 0 = 0 := by linarith
      rw [h0] at hP
      nlinarith [sq_nonneg (z 1), sq_pos_of_pos ha]
    · exact h
  have hx : z 0 = d.a ∨ z 0 = -d.a := by
    dsimp [polyP] at hP
    rw [h1] at hP
    have : (z 0 - d.a) * (z 0 + d.a) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hx with h | h
  · left; funext k; fin_cases k <;> simp [h, h1]
  · right; funext k; fin_cases k <;> simp [h, h1]

theorem odd6_hbm221 (d : Data) (ha : 0 < d.a)
    (b m : SpatialPoint → PairValue)
    (hstrand : ∀ y : ℝ, 0 < y → b ![d.a, 0, y] = 0 ∧ b ![-d.a, 0, y] = 0)
    (hoff : ∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
      m z = muQuotient d b z)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    b z = Real.sqrt 2 • conjugateProduct d (m z) z := by
  by_cases hR : (polyP d z)^2 + (polyQ z)^2 = 0
  · have hb : b z = 0 := by
      rcases divisor_strands d ha z hR with h | h
      · simpa only [← h] using (hstrand (z 2) hz).1
      · simpa only [← h] using (hstrand (z 2) hz).2
    have hP : polyP d z = 0 := by nlinarith [sq_nonneg (polyP d z), sq_nonneg (polyQ z)]
    have hQ : polyQ z = 0 := by nlinarith [sq_nonneg (polyP d z), sq_nonneg (polyQ z)]
    rw [hb]
    ext k; fin_cases k <;> simp [conjugateProduct, hP, hQ]
  · rw [hoff z hz hR]
    exact quotient_inverse d b z hR

end KerRealOddSixHbm221
