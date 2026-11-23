import PhysicalIntegralVariance
import WeightedPairIntegral

noncomputable section
namespace KWPhysicalPairCoefficient
open KWPolarizedWeight KWIntervalVariance KWGeometryBounds

def pairAmplitude (remaining : List (ℝ × ℝ)) (x w y r s : ℝ) : ℝ :=
  KWWeightedPairIntegral.F intervalMeasure (physicalWeight remaining x w y) id r s y

/-- The remaining factors are held fixed while the two distinguished radii vary. -/
def coefficient (remaining : List (ℝ × ℝ)) (x w y r s : ℝ) : ℝ :=
  (pairAmplitude remaining x w y r s *
      deriv (fun z => deriv (fun t => pairAmplitude remaining x w y t z) r) s -
    deriv (fun t => pairAmplitude remaining x w y t s) r *
      deriv (fun t => pairAmplitude remaining x w y r t) s) / (r*s)

theorem coefficient_identity (remaining : List (ℝ × ℝ)) (x w y r s : ℝ) :
    coefficient remaining x w y r s =
      y^4 * (KWPhysicalIntegralVariance.a remaining x w y * KWPhysicalIntegralVariance.c remaining x w y -
        (KWPhysicalIntegralVariance.b remaining x w y)^2) / (r*s) := by
  obtain ⟨h0,h1,h2⟩ := moment_integrability (physicalWeight remaining x w y)
    (physicalWeight_continuous remaining x w y).continuousOn
  unfold coefficient pairAmplitude
  rw [KWWeightedPairIntegral.determinant_identity intervalMeasure
    (physicalWeight remaining x w y) id h0 h1 h2 r s y]
  rfl

theorem coefficient_positive (remaining : List (ℝ × ℝ)) (x w y r s : ℝ)
    (hy : 0 < y) (hr : 0 < r) (hs : 0 < s) :
    0 < coefficient remaining x w y r s := by
  rw [coefficient_identity]
  exact div_pos (mul_pos (by positivity)
    (KWPhysicalIntegralVariance.physical_moment_variance_positive remaining x w y hy)) (mul_pos hr hs)

theorem physical_coefficient_positive (remaining : List (ℝ × ℝ)) (x w y p q u v : ℝ)
    (hy : 0 < y) :
    0 < coefficient remaining x w y (radius x w y p q) (radius x w y u v) :=
  coefficient_positive remaining x w y _ _ hy (radius_pos x w y p q hy) (radius_pos x w y u v hy)

def fullAmplitude (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  (y/2) * ∫ t, physicalWeight centers x w y t ∂intervalMeasure

/-- Two distinguished list positions are separated without removing repeated values. -/
theorem pairAmplitude_eq_full (remaining : List (ℝ × ℝ)) (x w y p q u v : ℝ) :
    pairAmplitude remaining x w y (radius x w y p q) (radius x w y u v) =
      fullAmplitude ((p,q)::(u,v)::remaining) x w y := by
  unfold pairAmplitude KWWeightedPairIntegral.F fullAmplitude
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [physicalWeight, productWeight, List.map_cons, List.prod_cons, id_eq]
  ring

theorem fullAmplitude_positive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    0 < fullAmplitude centers x w y := by
  apply mul_pos (div_pos hy (by norm_num : (0:ℝ)<2))
  exact interval_moment0_pos (physicalWeight centers x w y)
    (physicalWeight_continuous centers x w y).continuousOn
    (fun t ht => physicalWeight_positive centers x w y t hy ht.1)

end KWPhysicalPairCoefficient
