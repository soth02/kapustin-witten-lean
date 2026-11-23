import A3HeightSourceRescale
import A3PhysicalCoefficientData

noncomputable section
namespace KWA3HeightActualForcingLp
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3HeightForcingLp KWA3HeightSourceRescale KWA3ConstantPrincipalRows
open KWA3PhysicalCoefficientData MeasureTheory Set Filter
open scoped ENNReal

/-- Smoothness is needed only in the open half-space. The affine rescaling
maps the entire normalized ball into that open set. -/
theorem rescaled_forcing_aestronglyMeasurable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Point → E) (he : ContinuousOn e halfSpace)
    (p : Point) (hp : p ∈ halfSpace) :
    AEStronglyMeasurable (rescaledForcing p e) normalizedMeasure := by
  have hm : MapsTo (fun z : Point => p+(p 3) • z) normalizedBall halfSpace := by
    intro z hz
    exact (rescaled_height_bounds p z hp hz).1
  have hc : Continuous (fun z : Point => p+(p 3) • z) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hs : ContinuousOn (rescaledForcing p e) normalizedBall :=
    continuousOn_const.smul (he.comp hc.continuousOn hm)
  exact hs.aestronglyMeasurable normalizedBall_measurable

/-- The actual source has both required forcing memberships and their
explicit fixed-volume norm bounds. All constants precede every bend and
height center. No forcing estimate, measurability or PDE solution is assumed. -/
theorem small_actual_forcing_L3_L6 (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p ∈ halfSpace,
        MemLp (rescaledForcing p (physicalForcing (approximation d s))) 3 normalizedMeasure ∧
        MemLp (rescaledForcing p (physicalForcing (approximation d s))) 6 normalizedMeasure ∧
        eLpNorm (rescaledForcing p (physicalForcing (approximation d s))) 3 normalizedMeasure ≤
          ENNReal.ofReal (C*amplitudeSize s*p 3) * (volume normalizedBall) ^ (1/3 : ℝ) ∧
        eLpNorm (rescaledForcing p (physicalForcing (approximation d s))) 6 normalizedMeasure ≤
          ENNReal.ofReal (C*amplitudeSize s*p 3) * (volume normalizedBall) ^ (1/6 : ℝ) := by
  obtain ⟨C,hC,r,hr,hb⟩ := small_actual_rescaled_forcing d hd beta hI hb1 hb2
  obtain ⟨rs,hrs,hsmooth⟩ := small_actual_coefficient_source_smooth d hd hI.base.smooth
  refine ⟨C,hC,min r rs,lt_min hr hrs,?_⟩
  intro s hs p hp
  have he := (hsmooth s (hs.trans_le (min_le_right _ _))).2.continuousOn
  have hm := rescaled_forcing_aestronglyMeasurable _ he p hp
  have hsup := hb s (hs.trans_le (min_le_left _ _)) p hp
  refine ⟨fixed_ball_memLp _ _ hm hsup 3,fixed_ball_memLp _ _ hm hsup 6,?_⟩
  exact rescaled_forcing_L3_L6 p _ C (amplitudeSize s) hsup

end KWA3HeightActualForcingLp
