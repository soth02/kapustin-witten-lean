import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealKCIntWeightRatio224
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation

theorem radius_sq_compare (a κ : ℝ) (z z' : SpatialPoint)
    (hy : z 2 = z' 2)
    (hdist : (z 0 - z' 0)^2 + (z 1 - z' 1)^2 ≤ κ^2 * (z 2)^2) :
    (strandRadius a z)^2 ≤ (2 + 2*κ^2) * (strandRadius a z')^2 := by
  have hs (q : SpatialPoint) : (strandRadius a q)^2 =
      (q 0-a)^2 + (q 1)^2 + (q 2)^2 := by
    exact Real.sq_sqrt (by positivity)
  rw [hs, hs, hy] at *
  have hbase : (z 0-a)^2 + (z 1)^2 + (z' 2)^2 ≤
      2*((z' 0-a)^2 + (z' 1)^2 + (z' 2)^2) +
      2*((z 0-z' 0)^2 + (z 1-z' 1)^2) := by
    nlinarith [sq_nonneg ((z' 0-a)-(z 0-z' 0)),
      sq_nonneg (z' 1-(z 1-z' 1)), sq_nonneg (z' 2)]
  nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (z' 0-a)),
    mul_nonneg (sq_nonneg κ) (sq_nonneg (z' 1))]

theorem radius_product_compare (a κ : ℝ) (z z' : SpatialPoint)
    (hy : z 2 = z' 2)
    (hdist : (z 0-z' 0)^2 + (z 1-z' 1)^2 ≤ κ^2*(z 2)^2) :
    strandRadius a z * strandRadius (-a) z ≤
      (2+2*κ^2) * (strandRadius a z' * strandRadius (-a) z') := by
  have h₁ := radius_sq_compare a κ z z' hy hdist
  have h₂ := radius_sq_compare (-a) κ z z' hy hdist
  have hp := mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
  have hn (b : ℝ) (q : SpatialPoint) : 0 ≤ strandRadius b q := Real.sqrt_nonneg _
  have hl : 0 ≤ strandRadius a z * strandRadius (-a) z := mul_nonneg (hn _ _) (hn _ _)
  have hr : 0 ≤ (2+2*κ^2) * (strandRadius a z' * strandRadius (-a) z') :=
    mul_nonneg (by positivity) (mul_nonneg (hn _ _) (hn _ _))
  nlinarith [sq_nonneg (strandRadius a z * strandRadius (-a) z -
    (2+2*κ^2) * (strandRadius a z' * strandRadius (-a) z'))]

theorem kci_weight_ratio224 (d : Data) (M κ : ℝ) (weight : SpatialPoint → ℝ)
    (hW : WeightBound d.a M weight) (z z' : SpatialPoint)
    (hz : z ∈ spatialH) (hz' : z' ∈ spatialH) (hy : z 2 = z' 2)
    (hdist : (z 0 - z' 0) ^ 2 + (z 1 - z' 1) ^ 2 ≤ κ ^ 2 * (z 2) ^ 2) :
    weight z ≤ Real.exp (2 * M) * (2 + 2 * κ ^ 2) * weight z' := by
  have hu := (hW.2.2 z hz).2
  have hl := (hW.2.2 z' hz').1
  have hp := radius_product_compare d.a κ z z' hy hdist
  have hheight : 0 ≤ z 2 := le_of_lt hz
  have hfactor : 0 ≤ Real.exp (2*M) * (2+2*κ^2) := by positivity
  have he : Real.exp (2*M) * Real.exp (-M) = Real.exp M := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    weight z ≤ Real.exp M * z 2 * strandRadius d.a z * strandRadius (-d.a) z := hu
    _ = (Real.exp M * z 2) * (strandRadius d.a z * strandRadius (-d.a) z) := by ring
    _ ≤ (Real.exp M * z 2) * ((2+2*κ^2) *
        (strandRadius d.a z' * strandRadius (-d.a) z')) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Real.exp (2*M)*(2+2*κ^2)) *
        (Real.exp (-M)*z' 2*strandRadius d.a z'*strandRadius (-d.a) z') := by
      rw [← hy]
      calc
        _ = (Real.exp (2*M)*Real.exp (-M)) * z 2 * (2+2*κ^2) *
            (strandRadius d.a z'*strandRadius (-d.a) z') := by rw [he]; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hfactor

end KerRealKCIntWeightRatio224
