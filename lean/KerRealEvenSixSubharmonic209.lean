import KerRealSubharmonicDifferential1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixSubharmonic209
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure

theorem sum_sq_subharmonic209 (F G : SpatialPoint → ℝ)
    (hF : KerRealSubharmonicCalculus1153.Smooth F)
    (hG : KerRealSubharmonicCalculus1153.Smooth G)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hsum : 0 ≤ F z * (KerRealSubharmonicCalculus1153.D 0 (KerRealSubharmonicCalculus1153.D 0 F) z +
        KerRealSubharmonicCalculus1153.D 1 (KerRealSubharmonicCalculus1153.D 1 F) z +
        KerRealSubharmonicCalculus1153.D 2 (KerRealSubharmonicCalculus1153.D 2 F) z) +
      G z * (KerRealSubharmonicCalculus1153.D 0 (KerRealSubharmonicCalculus1153.D 0 G) z +
        KerRealSubharmonicCalculus1153.D 1 (KerRealSubharmonicCalculus1153.D 1 G) z +
        KerRealSubharmonicCalculus1153.D 2 (KerRealSubharmonicCalculus1153.D 2 G) z)) :
    0 ≤ KWCoordinateLaplacian.laplacian
      (fun p => (F ![p.1, p.2.1, p.2.2])^2 + (G ![p.1, p.2.1, p.2.2])^2) (z 0, z 1, z 2) := by
  rw [KerRealSubharmonicCalculus1153.laplacian_D1153 _ ((hF.pow 2).add (hG.pow 2)) z hz]
  rw [KerRealSubharmonicCalculus1153.second_sum_squares1153 F G hF hG 0 z hz,
    KerRealSubharmonicCalculus1153.second_sum_squares1153 F G hF hG 1 z hz,
    KerRealSubharmonicCalculus1153.second_sum_squares1153 F G hF hG 2 z hz]
  nlinarith [sq_nonneg (KerRealSubharmonicCalculus1153.D 0 F z),
    sq_nonneg (KerRealSubharmonicCalculus1153.D 1 F z),
    sq_nonneg (KerRealSubharmonicCalculus1153.D 2 F z),
    sq_nonneg (KerRealSubharmonicCalculus1153.D 0 G z),
    sq_nonneg (KerRealSubharmonicCalculus1153.D 1 G z),
    sq_nonneg (KerRealSubharmonicCalculus1153.D 2 G z)]

end KerRealEvenSixSubharmonic209
