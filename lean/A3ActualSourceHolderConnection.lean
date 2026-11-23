import A3ActualSourceHolderFixedData

noncomputable section
namespace KWA3ActualSourceHolderConnection
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWOrdinaryGeometryRegularity KWOrdinaryGeometryBounds KWActualNormalizedSource
open KWOrdinaryFrameFields KWActualSourceTransport
open KWA3HolderSpace KWA3InitialHolderData KWA3ActualSourceHolderConnectionJet
open KWA3ActualSourceHolderFixedData KWA3ActualBackgroundHolderGeometry Set
open scoped ContDiff

/-- A global geometric radius, chosen before any compact ordinary window,
supplies C-infinity actual geometry and canonical reference derivatives. -/
theorem small_geometry_jet_smooth (d : Data) (hd : ValidData d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ValidGeometry d s ∧ ContDiff ℝ (∞ : WithTop ℕ∞) (coefficients d s) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (geometryJet d s) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rc,hrc,hc⟩ := small_joint_coefficients d hd
  obtain ⟨rj,hrj,hj⟩ := small_joint_reference_jets d hd
  refine ⟨min rg (min rc rj),lt_min hrg (lt_min hrc hrj),?_⟩
  intro s hs
  have hc' : ContDiff ℝ (∞ : WithTop ℕ∞) (coefficients d s) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (hc s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))) p).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  have hj' : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>fderiv ℝ (coefficients d s) p) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (hj s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))) p).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨(hg s (hs.trans_le (min_le_left _ _))).1,hc',hc'.prodMk hj'⟩

/-- The normalized full directional connection jet is now supplied from
actual data. In particular its canonical scalar Hessian, regularizer first
jets and retained spin multiplier are not assumed Holder inputs. The one
explicit new analytic input is the scalar Schauder estimate. -/
theorem small_actual_connection_jet_holder (d : Data) (hd : ValidData d)
    (beta : ℝ) (hb : 0≤beta) (hb2 : beta<2)
    (hI : KWPackagedScalarImport.I0 d beta)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ∀K:Set BoundaryPoint,IsCompact K → K⊆ordinaryBoundary d →
      ∃eta:ℝ,0<eta ∧ eta≤1 ∧
        WeightedHolderOn (heightWindow K eta) 0 (1/3)
          (fun p=>heightWeight beta (p 3) • directionalJets d s (connectionCoefficients d s) p) := by
  obtain ⟨rho,hrho,hgeo⟩ := small_geometry_jet_smooth d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs K hK ho
  obtain ⟨hg,hc,hj⟩ := hgeo s hs
  obtain ⟨eta,heta,heta1,hdata⟩ := compact_normalized_fixed_data_holder d beta hb hb2 hI hSch K hK ho
  have hΩ := heightWindow_height K eta heta1
  have hG : WeightedHolderOn (heightWindow K eta) 0 (1/3) (geometryJet d s) :=
    compact_coefficient_holder Set.univ (closedHeightWindow K) (heightWindow K eta)
      (geometryJet d s) isOpen_univ (closedHeightWindow_compact K hK) (subset_univ _)
      (hj.of_le (by norm_num)).contDiffOn (heightWindow_subset_closed K eta heta1)
      hΩ (1/3) (by norm_num) (by norm_num)
  exact ⟨eta,heta,heta1,actual_connection_jet_holder d hd hI.base.smooth beta (1/3) s hg
    (heightWindow K eta) hΩ (fun p _=>hc.differentiable (by norm_num) p) hG hdata⟩

end KWA3ActualSourceHolderConnection
