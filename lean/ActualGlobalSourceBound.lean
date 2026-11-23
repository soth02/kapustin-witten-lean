import ActualThinIntegralBound
import OrdinaryMiddleBand
import OrdinaryTransitionRegion

/-! Global weighted source estimate for the literal two-strand approximation.
The four-region cover and outside-window vanishing are derived from the actual
maps and sources. I0 and the extra order-two thin scalar hypothesis remain
explicit. This certifies a source estimate, not a nonlinear inverse or an
exact curved solution. -/
noncomputable section
namespace KWActualGlobalSourceBound
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetScalarImport
open KWTargetScalarResidualInput KWTargetSource KWTargetEnergy KWTargetBoundary
open KWTargetFermiCoreFiniteSource KWOrdinaryThinIntegral KWOrdinaryTransitionRegion
open KWTargetFermiVolume KWTargetBentSupport
open MeasureTheory Set Filter
open scoped ENNReal

private def coverRegion (d:Data) (s:Amplitude) (eta:ℝ) : Set Point :=
  ((collarMap d s '' coreRegion d 0 ∪ collarMap d s '' coreRegion d 1) ∪
    collarMap d s '' thinRegion d eta) ∪ {p:Point | eta≤p 3}

private theorem cover_measurable (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (eta:ℝ) : MeasurableSet (coverRegion d s eta) :=
  (((collar_image_measurable d s hg _ (coreRegion_measurable d 0)).union
    (collar_image_measurable d s hg _ (coreRegion_measurable d 1))).union
    (collar_image_measurable d s hg _ (thin_measurable d hd eta))).union
    (isClosed_le continuous_const (continuous_apply 3)).measurableSet

private theorem cover_or_zero (d:Data) (hd:ValidData d) (hI0:I0 d)
    (s:Amplitude) (hg:ValidGeometry d s) (eta:ℝ) (hetaY:eta<d.Y)
    (P:Point) (hP:P∈halfSpace) :
    P∈coverRegion d s eta ∨ approximationSource d s P=0 := by
  by_cases habove:eta≤P 3
  · exact Or.inl (Or.inr habove)
  by_cases hwin:boundaryPoint P∈window d
  · have hthin:P 3<eta:=lt_of_not_ge habove
    rcases physical_low_cover d hd s hg P hwin hP (hthin.trans hetaY) with h0|h1|ho
    · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    · obtain ⟨p,hp,he⟩:=ho
      have hheight:p 3=P 3:=by
        calc p 3=collarMap d s p 3:=(collarMap_height d s p).symm
             _=P 3:=congrFun he 3
      have ht:p∈thinRegion d eta:=⟨hp.1,hp.2.1,by rw [hheight]; exact hthin⟩
      exact Or.inl (Or.inl (Or.inr ⟨p,ht,he⟩))
  · exact Or.inr (KWTargetApproximationSpatialSupport.source_outside_zero
      d hd hI0.smooth hI0.equation s hg P hP hwin)

private theorem integral_eq_cover (d:Data) (hd:ValidData d) (hI0:I0 d)
    (s:Amplitude) (hg:ValidGeometry d s) (eta nu:ℝ) (hetaY:eta<d.Y) :
    (∫⁻P,ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
      ∂halfSpaceMeasure)=
    ∫⁻P in coverRegion d s eta,
      ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
        ∂halfSpaceMeasure := by
  rw [←lintegral_indicator (cover_measurable d hd s hg eta)]
  apply lintegral_congr_ae
  have hh:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [ae_restrict_mem hh] with P hP
  by_cases hc:P∈coverRegion d s eta
  · simp [hc]
  · have hz:approximationSource d s P=0:=(cover_or_zero d hd hI0 s hg eta hetaY P hP).resolve_left hc
    simp [hc,sourceDensity,weightedSource,hz]

/-- One real constant and positive amplitude radius precede every bend.
The actual global 21-component weighted squared source integral is finite
and bounded quadratically in amplitude. The scalar import I0 and the extra
ThinScalarJets hypothesis remain visible; no source bound is supplied. -/
theorem global_weighted_source_bound (d:Data) (hd:ValidData d) (hI0:I0 d)
    (nu beta:ℝ) (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2)
    (hgap:3/2+nu<beta) (hThin:ThinScalarJets d beta) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      (∫⁻P,ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻P,ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
        ∂halfSpaceMeasure)<⊤ := by
  have hnu1:nu<1/2:=by linarith
  have hbcore:1+nu≤beta:=by linarith
  obtain ⟨eta,heta,hetaY,rt,hrt,Kt,hKt,hthin⟩:=
    KWActualThinIntegralBound.actual_thin_integral_bound
      d hd hI0.smooth hI0.equation beta nu hb1 hb2 hThin hgap
  obtain ⟨Kc,hKc,rc,hrc,hcore⟩:=small_bend_finite_core_bound
    d hd hI0 nu beta hnu hnu1 hbcore hThin
  obtain ⟨Ka,hKa,ra,hra,habove⟩:=KWOrdinaryMiddleBand.above_positive_height
    d hd hI0.smooth hI0.equation nu eta heta
  let K:ℝ:=2*Kc+Kt+Ka
  have hK:0≤K:=by dsimp [K]; positivity
  refine ⟨K,hK,min rt (min rc ra),lt_min hrt (lt_min hrc hra),?_⟩
  intro s hsmall
  have hst:amplitudeSize s<rt:=hsmall.trans_le (min_le_left _ _)
  have hsc:amplitudeSize s<rc:=hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsa:amplitudeSize s<ra:=hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hg,hcs⟩:=hcore s hsc
  have hts:=(hthin s hst).1
  have has:(∫⁻P in {p:Point | eta≤p 3},
      ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
        ∂halfSpaceMeasure)≤ENNReal.ofReal (Ka*(amplitudeSize s)^2):=by
    have hsub:{p:Point | eta≤p 3}⊆halfSpace:=fun _ hp=>heta.trans_le hp
    simpa only [halfSpaceMeasure,Measure.restrict_restrict_of_subset hsub] using habove s hsa
  let f:Point→ℝ≥0∞:=fun P=>ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
  let A:Set Point:=collarMap d s '' coreRegion d 0
  let B:Set Point:=collarMap d s '' coreRegion d 1
  let T:Set Point:=collarMap d s '' thinRegion d eta
  let H:Set Point:={p:Point | eta≤p 3}
  have hfinal:(∫⁻P,f P ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2):=by
    calc
      _=∫⁻P in ((A∪B)∪T)∪H,f P ∂halfSpaceMeasure:=
        integral_eq_cover d hd hI0 s hg eta nu hetaY
      _≤((∫⁻P in A,f P ∂halfSpaceMeasure)+(∫⁻P in B,f P ∂halfSpaceMeasure))+
        (∫⁻P in T,f P ∂halfSpaceMeasure)+(∫⁻P in H,f P ∂halfSpaceMeasure):=
        (lintegral_union_le f ((A∪B)∪T) H).trans (add_le_add_right
          ((lintegral_union_le f (A∪B) T).trans
            (add_le_add_right (lintegral_union_le f A B) _)) _)
      _≤(ENNReal.ofReal (Kc*(amplitudeSize s)^2)+ENNReal.ofReal (Kc*(amplitudeSize s)^2))+
          ENNReal.ofReal (Kt*(amplitudeSize s)^2)+ENNReal.ofReal (Ka*(amplitudeSize s)^2):=
        add_le_add (add_le_add (add_le_add (hcs 0).1 (hcs 1).1) hts) has
      _=ENNReal.ofReal (K*(amplitudeSize s)^2):=by
        rw [←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp [K]
        ring
  exact ⟨hfinal,hfinal.trans_lt ENNReal.ofReal_lt_top⟩

end KWActualGlobalSourceBound
