import A3HeightSourceRescale
import A3HeightWeightAbsorption

noncomputable section
namespace KWA3HeightWeightedForcing
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWA3ConstantPrincipalRows KWA3HeightForcingLp KWA3HeightSourceRescale
open KWA3HeightWeightAbsorption MeasureTheory
open scoped ENNReal

/-- Actual rescaled source control in the SAME target weight as074's L4
estimate. Constants precede the bend, exponent, center and point on the ball.
No desired source bound, inverse or quantitative elliptic conclusion is a premise. -/
theorem small_actual_weighted_forcing (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ nu : ℝ, nu ≤ 1 → ∀ p ∈ halfSpace, p 3 ≤ H →
      ∀ z ∈ normalizedBall,
        ‖rescaledForcing p (physicalForcing (approximation d s)) z‖ ≤
          C * amplitudeSize s * weight nu (p 3) := by
  obtain ⟨C,hC,rho,hrho,hb⟩ := small_actual_rescaled_forcing d hd beta hI hb1 hb2
  refine ⟨C*(1+H),mul_nonneg hC (by linarith),rho,hrho,?_⟩
  intro s hs nu hnu p hp hpH z hz
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  calc
    _ ≤ C*amplitudeSize s*p 3 := hb s hs p hp z hz
    _ ≤ C*amplitudeSize s*((1+H)*weight nu (p 3)) :=
      mul_le_mul_of_nonneg_left (height_le_weight nu (p 3) H hnu hp hpH) (mul_nonneg hC ha)
    _ = _ := by ring

/-- Both forcing norms needed by the quantitative C0 bootstrap now have
actual amplitude-times-weight bounds; the finite ball-volume constants remain
visible. This is a data estimate, not the classical elliptic theorem. -/
theorem small_actual_weighted_forcing_L3_L6 (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ nu : ℝ, nu ≤ 1 → ∀ p ∈ halfSpace, p 3 ≤ H →
        eLpNorm (rescaledForcing p (physicalForcing (approximation d s))) 3 normalizedMeasure ≤
          ENNReal.ofReal (C*amplitudeSize s*weight nu (p 3)) * (volume normalizedBall)^(1/3 : ℝ) ∧
        eLpNorm (rescaledForcing p (physicalForcing (approximation d s))) 6 normalizedMeasure ≤
          ENNReal.ofReal (C*amplitudeSize s*weight nu (p 3)) * (volume normalizedBall)^(1/6 : ℝ) := by
  obtain ⟨C,hC,rho,hrho,hb⟩ := small_actual_weighted_forcing d hd beta hI hb1 hb2 H hH
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs nu hnu p hp hpH
  constructor
  · simpa only [ENNReal.toReal_ofNat,one_div] using
      fixed_ball_eLpNorm_bound _ _ (hb s hs nu hnu p hp hpH) 3
  · simpa only [ENNReal.toReal_ofNat,one_div] using
      fixed_ball_eLpNorm_bound _ _ (hb s hs nu hnu p hp hpH) 6

end KWA3HeightWeightedForcing
