import A3InitialHolderAssembly
import A3InitialHolderNormalization
import A3QuantitativeHeightEntry

noncomputable section
namespace KWA3SameCorrectionHolder
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWRegularityImports KWA2AlignedQuadratic
open KWA3PhysicalWeakField KWA3QuantitativeLocalC0 KWA3QuantitativeHeightEntry
open KWA3InitialHolderAssembly KWA3InitialHolderNormalization KWA3InitialHolderData
open KWA3LinearHolder KWA3HolderSpace KWA3RotationPhysical KWA3GaugeActualFirstJets
open MeasureTheory Set

/-- The quantitative C0 hypothesis of the intermediate consumer is discharged
by076 for the same smooth solved representative of the original carrier.
The two finite classical local estimates remain explicit hypotheses. -/
theorem small_same_correction_holder (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1<beta) (hb2 : beta<2)
    (nu : ℝ) (hnu : 0<nu) (hnu1 : nu≤1) (E : ℝ) (hE : 0≤E)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀X : EnergyCarrier nu,‖X‖≤E*amplitudeSize s →
      ∀v : Correction,SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      (∀p∈halfSpace,augmentedSource (approximation d s) v p=0) →
      ∀K : Set BoundaryPoint,IsCompact K → ∃eta : ℝ,0<eta ∧ eta≤1 ∧
        WeightedHolderOn (heightWindow K eta) (nu-1) (1/3) (correctionValue v) := by
  obtain ⟨r0,hr0,hpoint⟩ := small_actual_compact_height_control d hd beta hI hb1 hb2
    nu hnu hnu1 E hE hC0
  obtain ⟨rh,hrh,hholder⟩ := small_actual_initial_holder d hd beta hI hb1 hb2
    nu hnu.le hnu1 hlinear
  refine ⟨min r0 rh,lt_min hr0 hrh,?_⟩
  intro s hs X hX v hv he hsolve K hK
  exact hholder s (hs.trans_le (min_le_right _ _)) v hv
    (hpoint s (hs.trans_le (min_le_left _ _)) X hX v hv he hsolve) hsolve K hK

/-- Initial Holder entry for the actual normalized correction in081's fixed
ordinary-model equation. The same smaller collar and same original field are
retained; no full-unit-cylinder estimate is smuggled into the transport. -/
theorem small_same_correction_normalized_holder (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1<beta) (hb2 : beta<2)
    (nu : ℝ) (hnu : 0<nu) (hnu1 : nu≤1) (E : ℝ) (hE : 0≤E)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀X : EnergyCarrier nu,‖X‖≤E*amplitudeSize s →
      ∀v : Correction,SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      (∀p∈halfSpace,augmentedSource (approximation d s) v p=0) →
      ∀K : Set BoundaryPoint,IsCompact K → Convex ℝ K → K⊆physicalOrdinary d s →
        ∃eta : ℝ,0<eta ∧ eta≤1 ∧
          WeightedHolderOn (heightWindow K eta) (nu-1) (1/3) (correctionValue v) ∧
          WeightedHolderOn (heightWindow K eta) (nu-1) (1/3)
            (correctionValue (normalizeCorrection d s v)) := by
  obtain ⟨rh,hrh,hholder⟩ := small_same_correction_holder d hd beta hI hb1 hb2
    nu hnu hnu1 E hE hC0 hlinear
  obtain ⟨rn,hrn,hnorm⟩ := small_normalized_height_window d hd
  refine ⟨min rh rn,lt_min hrh hrn,?_⟩
  intro s hs X hX v hv he hsolve K hK hconv hKU
  obtain ⟨eta,heta,heta1,hentry⟩ := hholder s (hs.trans_le (min_le_left _ _))
    X hX v hv he hsolve K hK
  exact ⟨eta,heta,heta1,hentry,hnorm s (hs.trans_le (min_le_right _ _)) K hK hconv hKU
    eta heta1 (nu-1) (1/3) (by norm_num) (by norm_num) v hentry⟩

end KWA3SameCorrectionHolder
