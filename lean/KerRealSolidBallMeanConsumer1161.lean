import KerRealSolidBallMean1161
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace KerRealSolidBallMeanConsumer1161

theorem original_mean_supplier : BallMeanBinding1157.OriginalMeanTarget :=
  KerRealSolidBallMean1161.original_solid_ball_mean1161

theorem expanded (h : KWA3StaticSlices.SpatialPoint → ℝ)
    (hh : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h KWA3SliceCore.spatialH)
    (hlap : ∀ z ∈ KWA3SliceCore.spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian
        (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2))
    (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWA3SliceCore.spatialH)
    (r : ℝ) (hr : 0 < r) (hry : r ≤ z 2 / 2) :
    (volume {w : KWA3StaticSlices.SpatialPoint |
      ∑ j : Fin 3, (w j - z j)^2 < r^2}).toReal * h z ≤
      ∫ w in {w : KWA3StaticSlices.SpatialPoint |
        ∑ j : Fin 3, (w j - z j)^2 < r^2}, h w :=
  original_mean_supplier h hh hlap z hz r hr hry

theorem spatial_measure_supplier (h : KWA3StaticSlices.SpatialPoint → ℝ)
    (hh : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h KWA3SliceCore.spatialH)
    (hlap : ∀ z ∈ KWA3SliceCore.spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian
        (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2))
    (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWA3SliceCore.spatialH)
    (r : ℝ) (hr : 0 < r) (hry : r ≤ z 2 / 2) :
    (volume (BallMeanBinding1157.qball z r)).toReal * h z ≤
      ∫ w in BallMeanBinding1157.qball z r, h w ∂KWA3SliceMeasure.spatialMeasure := by
  rw [BallMeanBinding1157.original_restricted_integral h z r hz hr hry]
  exact original_mean_supplier h hh hlap z hz r hr hry
end KerRealSolidBallMeanConsumer1161
