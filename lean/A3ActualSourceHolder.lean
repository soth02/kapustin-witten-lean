import A3ActualSourceHolderSlots
import A3ActualConnectionRemainderHolder
import A3ActualHiggsJetHolder

noncomputable section
namespace KWA3ActualSourceHolder
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWActualNormalizedSource KWActualSourceDifference KWOrdinaryGeometryBounds
open KWA3HolderSpace KWA3InitialHolderData KWA3ActualBackgroundHolderGeometry
open KWA3ActualSourceHolderPolynomial KWA3ActualSourceHolderConnection
open KWA3ActualSourceHolderConnectionJet KWA3ActualSourceHolderFixedData
open KWA3ActualSourceHolderSlots KWA3ActualLowerScalarHolder
open KWA3ActualConnectionRemainderHolder KWA3ActualHiggsJetHolder Set

/-- Actual ordinary source Holder regularity. Every one of the eleven
normalized slots is derived from the named scalar background, the explicit
scalar Schauder estimate and constructed smooth geometry. The geometry
radius precedes the bend and every compact ordinary window. No normalized
input, source bound, source regularity or boundary conclusion is a premise. -/
theorem small_actual_frame_source_holder (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hb1 : 1<beta) (hb2 : beta<2)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ∀K:Set BoundaryPoint,IsCompact K → K⊆ordinaryBoundary d →
      ∃eta:ℝ,0<eta ∧ eta≤1 ∧
        WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (actualFrameSource d s) := by
  obtain ⟨rho,hrho,hgeo⟩ := small_geometry_jet_smooth d hd
  refine ⟨rho,hrho,?_⟩
  intro s hsmall K hK ho
  obtain ⟨hg,hc,hj⟩ := hgeo s hsmall
  have hb : 0≤beta := by linarith
  obtain ⟨e,he,he1,_hv,hgrad,_hexp⟩ := compact_lower_scalar_holder d beta hb hI K hK ho
  obtain ⟨f,hf,hf1,hfixed⟩ := compact_normalized_fixed_data_holder d beta hb hb2 hI hSch K hK ho
  obtain ⟨g,hg0,hg1,hhiggs,hhiggsjet⟩ := compact_higgs_jet_holder d beta hb hI hSch K hK ho
  let eta := min e (min f g)
  have heta : 0<eta := lt_min he (lt_min hf hg0)
  have heta1 : eta≤1 := (min_le_left _ _).trans he1
  have sube : heightWindow K eta⊆heightWindow K e :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩
  have subf : heightWindow K eta⊆heightWindow K f :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have subg : heightWindow K eta⊆heightWindow K g :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hΩ := heightWindow_height K eta heta1
  obtain ⟨ha,hB,hT⟩ := compact_connection_remainder_holder d hd s hg K hK ho eta beta heta1 hb2
    (weightedHolder_mono hgrad sube)
  have hG : WeightedHolderOn (heightWindow K eta) 0 (1/3) (geometryJet d s) :=
    compact_coefficient_holder Set.univ (closedHeightWindow K) (heightWindow K eta)
      (geometryJet d s) isOpen_univ (closedHeightWindow_compact K hK) (subset_univ _)
      (hj.of_le (by norm_num)).contDiffOn (heightWindow_subset_closed K eta heta1)
      hΩ (1/3) (by norm_num) (by norm_num)
  have hA := actual_connection_jet_holder d hd hI.base.smooth beta (1/3) s hg
    (heightWindow K eta) hΩ (fun p _=>hc.differentiable (by norm_num) p) hG
    (weightedHolder_mono hfixed subf)
  have hInput := normalized_input_holder d hd hI.base.smooth beta hb hb2 s hg hc
    K hK ho eta heta1 hA hB hT ha (weightedHolder_mono hhiggs subg)
    (weightedHolder_mono hhiggsjet subg)
  exact ⟨eta,heta,heta1,actual_frame_source_holder d hI.base.smooth beta (1/3) s hg
    (heightWindow K eta) hΩ (fun _ hp=>ho hp.1) hInput⟩

end KWA3ActualSourceHolder
