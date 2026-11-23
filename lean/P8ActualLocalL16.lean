import P8ActualUniformBound
import P8CutoffGain
import P8LocalDomain

noncomputable section
set_option autoImplicit false
namespace KWP8ActualGain
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWWeakClifford KWP8ActualSobolev KWP4Absorption
open KWP8Gain KWP4LocalCutoff MeasureTheory Set Filter
open scoped ENNReal

/-- The second critical gain for the original physical weak field.

Every interior point has an open neighborhood on which this same 24-component
field belongs to L16. No nonlinear testing, improved norm, PDE on approximants,
or smooth representative is supplied as a premise. ValidGeometry is explicit;
the original EuclideanEntry supplies the equation and the small local L4 norm.
This is not SmallInteriorSmoothing and removes no analytic supplier. -/
theorem actual_local_L16 (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p∈halfSpace) :
    ∃N : Set Point,IsOpen N ∧ p∈N ∧ N⊆halfSpace ∧
      MemLp (fieldVector (physicalField d s nu X)) 16 (volume.restrict N) := by
  let δ := criticalThreshold gainCoefficient
  have hδ : 0<δ := criticalThreshold_pos gainCoefficient gainCoefficient_nonneg
  obtain ⟨η,hη,_,hηp,hu8,hn⟩ := KWP8LocalDomain.entry_small_support_L8_cutoff d s hg nu hnu X he p hp
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hsmall : (eLpNorm (fieldVector (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (tsupport η))).toReal≤criticalThreshold gainCoefficient := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
    simpa only [ENNReal.toReal_ofReal hδ.le] using ht
  obtain ⟨C,hC,hbound⟩ := actual_uniform_p8_norm d s hg nu hnu X he η hη hu8 hsmall
  let N : Set Point := {q | (1/2:ℝ)<η q}
  obtain ⟨hNo,hNp,hNH⟩ := cutoff_positive_neighborhood η hη p hηp
  have hNK : N⊆tsupport η := by
    intro q hq
    apply subset_tsupport η
    change η q≠0
    linarith [show (1/2:ℝ)<η q from hq]
  have hU : AEStronglyMeasurable (fieldVector (physicalField d s nu X))
      (volume.restrict (tsupport η)) := by
    have hu := (he.2.2.1 (tsupport η) hη.2.1).1
    rwa [show halfSpaceMeasure.restrict (tsupport η)=volume.restrict (tsupport η) from
      Measure.restrict_restrict_of_subset hη.2.2] at hu
  refine ⟨N,hNo,hNp,hNH,?_⟩
  exact cutoff_truncation_L4_implies_L16 volume (tsupport η) N hNo.measurableSet hNK
    η (fieldVector (physicalField d s nu X)) hU (fun _ hq=>le_of_lt hq) C hC
    (fun n=>hbound ((n:ℝ)+1) (by positivity))

end KWP8ActualGain
