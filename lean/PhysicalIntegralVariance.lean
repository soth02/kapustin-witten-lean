import PolarizedWeight
import IntervalVariance

noncomputable section
namespace KWPhysicalIntegralVariance
open KWPolarizedWeight KWIntegralVariance KWIntervalVariance

def a (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  moment0 intervalMeasure (physicalWeight centers x w y) / 2

def b (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  moment1 intervalMeasure (physicalWeight centers x w y) id / 2

def c (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  moment2 intervalMeasure (physicalWeight centers x w y) id / 2

/-- Actual normalized integral moments for any finite list of planar centers. -/
theorem physical_moment_variance (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    0 ≤ a centers x w y * c centers x w y - (b centers x w y)^2 := by
  have h := interval_moment_variance (physicalWeight centers x w y)
    (physicalWeight_continuous centers x w y).continuousOn
    (fun t ht => physicalWeight_nonnegative centers x w y t hy ht.1)
  unfold a b c
  nlinarith

/-- The product weight is strictly positive inside the interval, even for repeated roots. -/
theorem physical_moment_variance_positive (centers : List (ℝ × ℝ))
    (x w y : ℝ) (hy : 0 < y) :
    0 < a centers x w y * c centers x w y - (b centers x w y)^2 := by
  have h := interval_moment_variance_positive (physicalWeight centers x w y)
    (physicalWeight_continuous centers x w y).continuousOn
    (fun t ht => physicalWeight_nonnegative centers x w y t hy ht.1)
    (fun t ht => physicalWeight_positive centers x w y t hy ht.1)
  unfold a b c
  nlinarith

end KWPhysicalIntegralVariance
