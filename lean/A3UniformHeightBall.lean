import A3UniformPhysicalL4
import A3HeightBallWeight

noncomputable section
namespace KWA3UniformHeightBall
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWA3PhysicalWeakField KWA3EuclideanCoordinates KWA3UniformPhysicalL4 KWA3HeightBallWeight
open MeasureTheory Set
open scoped ENNReal

/-- Uniform physical height-ball entry from ValidData alone. Constants precede
the bend, nonnegative exponent, original carrier and arbitrary interior point.
There is no scalar equation, inverse, smoothness or regularity hypothesis. -/
theorem uniform_height_ball_L4 (d : Data) (hd : ValidData d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ nu : ℝ, 0 ≤ nu → ∀ X : EnergyCarrier nu,
        ∀ p ∈ halfSpace,
          euclideanBall p (p 3/4) ⊆ halfSpace ∧
          eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
            (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) ≤
          ENNReal.ofReal (C * (5/4 : ℝ)^nu * weight nu (p 3)) * ENNReal.ofReal ‖X‖ := by
  obtain ⟨C,hC,rho,hrho,hb⟩ := small_normalized_physical_L4 d hd
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs nu hnu X p hp
  refine ⟨fun q hq => (height_ball_bounds p q hp hq).1,?_⟩
  have hlocal := height_ball_l4_bound
    (euclideanState ∘ correctionValue (physicalField d s nu X)) nu hnu p hp
  have hglobal := hb s hs nu X
  have h := hlocal.trans (mul_le_mul_left' hglobal _)
  have ha : 0 ≤ (5/4 : ℝ)^nu := Real.rpow_nonneg (by norm_num) _
  have hw : 0 ≤ weight nu (p 3) := Real.rpow_nonneg (by
    exact le_of_lt (div_pos hp (by linarith [show 0 < p 3 from hp]))) _
  convert h using 1
  rw [ENNReal.ofReal_mul (mul_nonneg hC ha),ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul ha]
  ac_rfl

end KWA3UniformHeightBall
