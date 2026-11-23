import AlignedAugmentedSource
import ActualGlobalSourceBound

/-! Exact weighted eight-row forcing interface. The physical global bound
is imported from041, with all its scalar hypotheses visible. Coordinate
weight commutation uses the literal height-preserving alignment. No volume
change, aligned global integral, inverse or existence is proved here. -/
noncomputable section
namespace KWWeightedAugmentedSource
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWTargetSource KWAlignedAugmentedSource KWTargetScalarImport
open KWTargetScalarResidualInput
open MeasureTheory
open scoped ENNReal

def weightedOutput (nu:ℝ) (E:Output) : Output :=
  fun p=> (weight nu (p 3))⁻¹ • E p

theorem pullbackValue_smul (J:Matrix (Fin 4) (Fin 4) ℝ) (c:ℝ) (E:Value) :
    pullbackValue J (c • E)=c • pullbackValue J E := by
  ext r k
  fin_cases r <;>
    simp [pullbackValue,Finset.smul_sum,smul_smul,mul_comm,mul_left_comm,Finset.mul_sum]

theorem weight_zero_gauge (nu:ℝ) (E:Source) :
    weightedOutput nu (zeroGauge E)=zeroGauge (weightedSource nu E) := by
  ext p r k
  fin_cases r <;> simp [weightedOutput,zeroGauge,appendGauge,weightedSource]

theorem alignment_weight_commutes (d:Data) (s:Amplitude) (nu:ℝ) (E:Output) :
    coordinatePullback (alignment d s) (weightedOutput nu E)=
      weightedOutput nu (coordinatePullback (alignment d s) E) := by
  funext p
  simp only [coordinatePullback,weightedOutput,alignment_height,pullbackValue_smul]

/-- The actual21-row squared source integral is exactly the24-row augmented
forcing integral after adjoining the zero affine-gauge row. -/
theorem weighted_augmented_density (d:Data) (s:Amplitude) (nu:ℝ) (p:Point) :
    density (weightedOutput nu (augmentedSource (approximation d s) 0) p)=
      sourceDensity (weightedSource nu (approximationSource d s)) p := by
  have hz : augmentedSource (approximation d s) 0=zeroGauge (approximationSource d s) := by
    funext q
    exact augmented_zero _ _
  rw [hz,weight_zero_gauge,zero_gauge_density]

/-- Actual physical eight-row forcing, with the same constants before all
amplitudes as041. This is a source bound, not an energy bound on a correction. -/
theorem physical_augmented_global_bound (d:Data) (hd:ValidData d) (hI0:I0 d)
    (nu beta:ℝ) (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2)
    (hgap:3/2+nu<beta) (hThin:ThinScalarJets d beta) :
    ∃ K:ℝ, 0≤K ∧ ∃ rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      (∫⁻p, ENNReal.ofReal
        (density (weightedOutput nu (augmentedSource (approximation d s) 0) p))
        ∂halfSpaceMeasure) ≤ ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻p, ENNReal.ofReal
        (density (weightedOutput nu (augmentedSource (approximation d s) 0) p))
        ∂halfSpaceMeasure) < ⊤ := by
  simpa only [weighted_augmented_density] using
    KWActualGlobalSourceBound.global_weighted_source_bound d hd hI0 nu beta hnu hb1 hb2 hgap hThin

end KWWeightedAugmentedSource
