import A3OrdinaryFiniteCover

noncomputable section
namespace KWA3OrdinaryFiniteCover
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWAlignedAugmentedSource KWA3InteriorRegularityAssembly
open KWA3QuantitativeLocalC0 KWA3PhysicalWeakField KWA3EndStaticCoefficient
open KWA3EndWeakAssembly KWA3LinearHolder KWA3SameCorrectionHolder
open KWA3HolderSpace KWA3InitialHolderData KWA3RotationPhysical KWA3GaugeActualFirstJets
open MeasureTheory Set

/-- The original082 weak-solution representative now has initial Holder
entry on every compact ordinary window, including windows surrounding
holes. The geometric and analytic bend radius precedes every compact set;
only the height cap and finite bound depend on the window. -/
theorem small_weak_initial_holder_all_compact (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0<nu) (hb1 : 1<beta) (hb2 : beta<2) (hgap : 3/2+nu<beta)
    (E : ℝ) (hE : 0≤E) (hC0 : ClassicalLocalC0)
    (hgradient : ScaledScalarGradient d) (hlinear : ClassicalLinearHolder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      LocalEllipticSmoothing d s nu hnu.le →
      ∀X : EnergyCarrier nu,WeakSolution d nu s X → ‖X‖≤E*amplitudeSize s →
      ∃v : Correction,SmoothRealization d nu s X v ∧
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
        GaugeOn d s v ∧ EquationsOn d s v ∧
        O1 d s (addCorrection (approximation d s) v) ∧
        K1 d s (addCorrection (approximation d s) v) ∧
        E1 d (addCorrection (approximation d s) v) ∧
        (∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
          ∃eta : ℝ,0<eta ∧ eta≤1 ∧
            WeightedHolderOn (heightWindow K eta) (nu-1) (1/3) (correctionValue v) ∧
            WeightedHolderOn (heightWindow K eta) (nu-1) (1/3)
              (correctionValue (normalizeCorrection d s v))) := by
  obtain ⟨rw,hrw,hweak⟩ := KWA3WeakHolderEntry.small_weak_initial_holder
    d hd beta nu hI hnu hb1 hb2 hgap E hE hC0 hgradient hlinear
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rw rg,lt_min hrw hrg,?_⟩
  intro s hs hsmooth X hX hnorm
  obtain ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,hE1,hholder⟩ :=
    hweak s (hs.trans_le (min_le_left _ _)) hsmooth X hX hnorm
  have hg := (hgeom s (hs.trans_le (min_le_right _ _))).1
  have hopen := physicalOrdinary_open d s hg
  refine ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,hE1,?_⟩
  intro K hK hKO
  have hvlocal : ∀J : Set BoundaryPoint,IsCompact J → Convex ℝ J →
      J⊆physicalOrdinary d s → ∃eta : ℝ,0<eta ∧ eta≤1 ∧
        WeightedHolderOn (heightWindow J eta) (nu-1) (1/3) (correctionValue v) := by
    intro J hJ hconv hJO
    obtain ⟨eta,heta,heta1,hv,_⟩ := hholder J hJ hconv hJO
    exact ⟨eta,heta,heta1,hv⟩
  have hnlocal : ∀J : Set BoundaryPoint,IsCompact J → Convex ℝ J →
      J⊆physicalOrdinary d s → ∃eta : ℝ,0<eta ∧ eta≤1 ∧
        WeightedHolderOn (heightWindow J eta) (nu-1) (1/3)
          (correctionValue (normalizeCorrection d s v)) := by
    intro J hJ hconv hJO
    obtain ⟨eta,heta,heta1,_,hv⟩ := hholder J hJ hconv hJO
    exact ⟨eta,heta,heta1,hv⟩
  obtain ⟨ev,hev,hev1,hv⟩ := weightedHolder_of_convex_windows
    (physicalOrdinary d s) hopen (nu-1) (1/3) (correctionValue v) hvlocal K hK hKO
  obtain ⟨en,hen,hen1,hn⟩ := weightedHolder_of_convex_windows
    (physicalOrdinary d s) hopen (nu-1) (1/3)
      (correctionValue (normalizeCorrection d s v)) hnlocal K hK hKO
  refine ⟨min ev en,lt_min hev hen,(min_le_left _ _).trans hev1,?_,?_⟩
  · exact weightedHolder_mono hv (fun p hp=>
      ⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩)
  · exact weightedHolder_mono hn (fun p hp=>
      ⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_right _ _)⟩)

end KWA3OrdinaryFiniteCover
