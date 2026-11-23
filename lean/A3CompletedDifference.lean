import A3L2Multiplier
import A3OutputL2
import A3CoefficientRegularity
import A1UniformBound

/-! The actual weighted aligned operator difference on L2 energy jets.
Its scalar input and actual coefficients are fixed; boundedness and
measurability are proved upstream, never new hypotheses of the capstone. -/
noncomputable section
namespace KWA3CompletedDifference
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWCoreEnergyFinite KWWeightedAugmentedSource
open KWA1JetCoefficients KWA1IntegralBound KWA1IntegralWeight
open KWA3OutputL2 KWA3L2Multiplier MeasureTheory Set Filter
open scoped ENNReal

def outputCoefficients (d:Data) (s:Amplitude) (nu:ℝ) (p:Point) :
    JetValue→L[ℝ]OutputValue :=
  packMap.comp (conjugatedCoefficients nu (differenceCoefficients d s) p)

/-- Faithful core restriction of a map on actual120-slot L2 jets. -/
def RepresentsDifference (d:Data) (s:Amplitude) (nu:ℝ)
    (T:JetL2→L[ℝ]OutputL2) : Prop :=
  ∀u:Correction, ∀hu:KWA2CoreSobolev.Core u,
    RepresentsOutput (weightedOutput nu (operatorDifference d s u))
      (T (coreRepresentative nu u hu))

theorem completed_difference (d:Data) (hd:ValidData d) (hI:KWTargetScalarImport.I0 d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∀nu:ℝ,0≤nu → ∃T:JetL2→L[ℝ]OutputL2,
        ‖T‖≤(5*(K*(1+nu)))*amplitudeSize s ∧
        RepresentsDifference d s nu T ∧
        ∀X:JetL2, (fun p=>T X p)=ᵐ[halfSpaceMeasure]
          (fun p=>outputCoefficients d s nu p (X p)) := by
  obtain ⟨K,hK,r,hr,hbound⟩:=KWA1UniformBound.uniform_geometry_and_coefficients d hd hI
  obtain ⟨r',hr',hreg⟩:=KWA3CoefficientRegularity.small_weighted_difference_regular d hd hI.smooth
  refine ⟨K,hK,min r r',lt_min hr hr',?_⟩
  intro s hs nu hnu
  obtain ⟨hg,hb⟩:=hbound s (hs.trans (min_le_left _ _))
  have hA: AEStronglyMeasurable (outputCoefficients d s nu) halfSpaceMeasure := by
    exact (continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable
      (hreg s (hs.trans (min_le_right _ _)) nu).2
  let C:ℝ:=(5*(K*(1+nu)))*amplitudeSize s
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hC:0≤C:=by dsimp [C]; positivity
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hnorm:∀ᵐ p ∂halfSpaceMeasure,‖outputCoefficients d s nu p‖≤C := by
    filter_upwards [ae_restrict_mem hH] with p hp
    calc
      _≤‖packMap‖*‖conjugatedCoefficients nu (differenceCoefficients d s) p‖:=
        ContinuousLinearMap.opNorm_comp_le _ _
      _≤5*((K*(1+nu))*amplitudeSize s):=by
        gcongr
        · exact packMap_bound
        · exact conjugated_coefficient_bound s nu K hnu hK _ hb p hp
      _=C:=by dsimp [C]; ring
  let T:=multiplier (outputCoefficients d s nu) hA C hC hnorm
  refine ⟨T,multiplier_norm _ hA C hC hnorm,?_,?_⟩
  · intro u hu
    have he:=coefficientExpansion_weighted d s nu _
      (KWA1ActualCoefficients.coefficient_expansion d s hg)
    filter_upwards [multiplier_represents _ hA C hC hnorm (coreRepresentative nu u hu),
      coreRepresentative_represents nu u hu,ae_restrict_mem hH] with p hT hu' hp
    change T (coreRepresentative nu u hu) p=pack (weightedOutput nu (operatorDifference d s u) p)
    rw [hT,hu',he u hu p hp]
    rfl
  · intro X
    exact multiplier_represents _ hA C hC hnorm X

end KWA3CompletedDifference
