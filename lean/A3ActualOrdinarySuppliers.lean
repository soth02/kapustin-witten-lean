import A3ActualSourceHolder
import A3ActualSourceHolderTransport
import A3ActualBackgroundHolder

/-! Simultaneous actual ordinary source/background Holder suppliers on one
physical window. Scalar existence remains in named I0, and scalar Schauder
remains the explicit classical local input. Neither desired Holder estimate
is assumed in this final consumer. -/
set_option autoImplicit false
noncomputable section
namespace KWA3ActualOrdinarySuppliers
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWA3HolderSpace KWA3InitialHolderData KWA3RotationPhysical
open KWA3TransportedOrdinaryAlgebra KWA3ActualSourceHolder
open KWA3ActualSourceHolderTransport KWA3ActualBackgroundHolder Set

theorem small_actual_ordinary_suppliers (d : Data) (hd : ValidData d) (beta : ℝ)
    (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1<beta) (hb2 : beta<2)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
        ∃eta : ℝ,0<eta ∧ eta≤1 ∧ eta≤d.Y ∧
          WeightedHolderOn (heightWindow K eta) (beta-2) (1/3:ℝ)
            (transportedResidual d s (approximation d s)) ∧
          WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ)
            (correctionValue (transportedDifference d s (approximation d s))) := by
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rt,hrt,htransport⟩ := small_actual_transported_source_holder d hd hI.base.smooth
  obtain ⟨rs,hrs,hsource⟩ := small_actual_frame_source_holder d hd beta hI hb1 hb2 hSch
  obtain ⟨rb,hrb,hbackground⟩ := small_actual_background_holder d hd beta hI hb1 hb2
  refine ⟨min rg (min rt (min rs rb)),lt_min hrg (lt_min hrt (lt_min hrs hrb)),?_⟩
  intro s hsmall K hK ho
  have hgs : amplitudeSize s<rg := hsmall.trans_le (min_le_left _ _)
  have hts : amplitudeSize s<rt := hsmall.trans_le
    ((min_le_right rg _).trans (min_le_left rt _))
  have hss : amplitudeSize s<rs := hsmall.trans_le
    ((min_le_right rg _).trans ((min_le_right rt _).trans (min_le_left rs rb)))
  have hbs : amplitudeSize s<rb := hsmall.trans_le
    ((min_le_right rg _).trans ((min_le_right rt _).trans (min_le_right rs rb)))
  have hg := (hgeom s hgs).1
  let J := (inverseBoundary d s) '' K
  have hJ : IsCompact J := hK.image (inverseBoundary_smooth d s hg).continuous
  have hJo : J⊆ordinaryBoundary d := by
    rintro q ⟨p,hp,rfl⟩
    exact ho hp
  obtain ⟨es,hes,hes1,hS⟩ := hsource s hss J hJ hJo
  obtain ⟨eb,heb,heb1,hebY,hB⟩ := hbackground s hbs K hK ho
  let eta := min es eb
  have heta : 0<eta := lt_min hes heb
  have heta1 : eta≤1 := (min_le_left _ _).trans hes1
  have hetaY : eta≤d.Y := (min_le_right _ _).trans hebY
  have subS : heightWindow J eta⊆heightWindow J es :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩
  have subB : heightWindow K eta⊆heightWindow K eb :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_right _ _)⟩
  refine ⟨eta,heta,heta1,hetaY,?_,weightedHolder_mono hB subB⟩
  exact htransport s hts K hK ho eta heta1 hetaY (beta-2) (1/3)
    (by norm_num) (by norm_num) (weightedHolder_mono hS subS)

end KWA3ActualOrdinarySuppliers
