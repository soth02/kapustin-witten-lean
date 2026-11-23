import A3CriticalGeometry
import A3UniformHeightBall

noncomputable section
namespace KWA3CriticalL4
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWA3PhysicalWeakField KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3CriticalGeometry
open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescaledValue (p : Point) (h : ℝ) (f : Point → E) (z : Point) : E :=
  h • f (dilationTranslation p h z)

/-- Exact four-dimensional Jacobian formula on the physical Euclidean ball.
The nonnegative integrand need not be measurable. -/
theorem critical_integral (p : Point) (h : ℝ) (hh : 0 < h) (g : Point → ℝ≥0∞) :
    (∫⁻ q in euclideanBall p (h/4), g q) =
      ∫⁻ z in normalizedBall, ENNReal.ofReal (h^4) * g (dilationTranslation p h z) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume normalizedBall_measurable
    (fun z (_ : z ∈ normalizedBall) => (dilationTranslation_derivative p h z).hasFDerivWithinAt)
    (dilationTranslation_injective p h hh.ne').injOn g
  rw [dilationTranslation_image p h hh] at he
  convert he using 1
  congr 1
  funext z
  have hd : (h • ContinuousLinearMap.id ℝ Point).det = h^4 := by
    rw [← (dilationTranslation_derivative p h z).fderiv,dilationTranslation_det]
  rw [hd,abs_of_nonneg (by positivity : 0 ≤ h^4)]

/-- L4 is exactly invariant under the critical first-order field scaling.
Both balls use the original physical coordinate measure. -/
theorem critical_eLpNorm (p : Point) (h : ℝ) (hh : 0 < h) (f : Point → E) :
    eLpNorm (rescaledValue p h f) 4 normalizedMeasure =
      eLpNorm f 4 (volume.restrict (euclideanBall p (h/4))) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat]
  congr 1
  rw [critical_integral p h hh]
  apply lintegral_congr
  intro z
  simp only [rescaledValue,enorm_smul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [Real.enorm_eq_ofReal hh.le]
  simp only [ENNReal.rpow_ofNat,ENNReal.ofReal_pow hh.le]

/-- On the positive-height physical ball, restriction of half-space measure
is literally restriction of physical Lebesgue measure. -/
theorem physical_ball_measure (p : Point) (hp : p ∈ halfSpace) :
    halfSpaceMeasure.restrict (euclideanBall p (p 3/4)) =
      volume.restrict (euclideanBall p (p 3/4)) := by
  apply Measure.restrict_restrict_of_subset
  intro q hq
  exact (KWA3HeightBallWeight.height_ball_bounds p q hp hq).1

/-- The actual completed carrier has precisely the same uniform L4 bound
after critical rescaling to the fixed ball. No PDE or regularity is assumed. -/
theorem uniform_rescaled_physical_L4 (d : Data) (hd : ValidData d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ nu : ℝ, 0 ≤ nu → ∀ X : EnergyCarrier nu,
        ∀ p ∈ halfSpace,
          eLpNorm (rescaledValue p (p 3)
            (euclideanState ∘ correctionValue (physicalField d s nu X))) 4 normalizedMeasure ≤
          ENNReal.ofReal (C * (5/4 : ℝ)^nu * weight nu (p 3)) * ENNReal.ofReal ‖X‖ := by
  obtain ⟨C,hC,r,hr,hb⟩ := KWA3UniformHeightBall.uniform_height_ball_L4 d hd
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs nu hnu X p hp
  rw [critical_eLpNorm p (p 3) hp,← physical_ball_measure p hp]
  exact (hb s hs nu hnu X p hp).2

end KWA3CriticalL4
