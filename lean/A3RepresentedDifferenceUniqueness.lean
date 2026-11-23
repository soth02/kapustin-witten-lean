import A3DifferenceCoerciveUniqueness
import A3UniquenessRadii

/-! Actual A1/A2 maps and fixed unweighted radii identify smooth represented
fields when their difference has the actual static graph equation. The graph
premise is exposed; no arbitrary target competitor is placed in it here. -/
noncomputable section
namespace KWA3RepresentedDifferenceUniqueness
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticGraph KWA3CoreCoerciveUniqueness
open KWA3DifferenceCoerciveUniqueness KWA3UniquenessRadii KWA3FieldFaithfulness

/-- The radii precede amplitudes. This is pointwise uniqueness for smooth
represented fields, not the wider target Competitor/Unique statement. -/
theorem uniform_represented_uniqueness (d:Data) (hd:ValidData d)
    (hI:KWTargetScalarImport.I0 d) (C:ℝ) (hC:0≤C)
    (hc:CoreLowerBound d hI.smooth 0 C) :
    ∃r:ℝ,0<r ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∃D:EnergyCarrier 0→L[ℝ]OutputL2,
      ∃Q:EnergyCarrier 0→L[ℝ]EnergyCarrier 0→L[ℝ]OutputL2,
        KWA3CarrierDifference.CoreRestriction d s 0 D ∧
        KWA2CompletedQuadratic.CoreRestriction d s 0 Q ∧
        ∀X Y:EnergyCarrier 0,‖X‖≤r → ‖Y‖≤r →
          (X-Y,-D (X-Y)-(Q X X-Q Y Y))∈closedGraph d hI.smooth 0 →
          ∀u v:Correction,SmoothCorrection u → SmoothCorrection v →
            Represents 0 u X.val → Represents 0 v Y.val → AgreeOnHalfSpace u v := by
  obtain ⟨KD,hKD,KQ,hKQ,ra,hra,hm⟩:=actual_difference_unique d hd hI C hC hc
  obtain ⟨hrd,hrr⟩:=radii_positive C KD KQ hC hKD hKQ
  refine ⟨competitorRadius C KQ,hrr,min ra (bendRadius C KD),lt_min hra hrd,?_⟩
  intro s hs
  obtain ⟨D,Q,hDc,hQc,_hD,_hQ,hu⟩:=hm s (hs.trans (min_le_left _ _))
  refine ⟨D,Q,hDc,hQc,?_⟩
  intro X Y hX hY hg u v hus hvs hurep hvrep
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hb:=uniform_absorption C KD KQ (amplitudeSize s) hC hKD hKQ ha
    (hs.trans (min_le_right _ _))
  have he:X=Y:=hu (competitorRadius C KQ) (lt_of_le_of_lt hb (by norm_num)) X Y hX hY hg
  exact represented_fields_of_equal_carriers 0 u v X Y hurep hvrep he hus hvs

end KWA3RepresentedDifferenceUniqueness
