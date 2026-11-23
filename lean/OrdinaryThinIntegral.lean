import OrdinaryTransitionRegion
import FermiVolumeChange
import WeightedResidualPowers
import JointInverse
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual four-dimensional weighted integration of an ordinary source bound.
The pointwise bound is a visible input to this integration lemma. Coordinate
volume is transported by the actual collar map and its absolute derivative
determinant; no measure-preservation or source-finiteness premise is used. -/
noncomputable section
namespace KWOrdinaryThinIntegral
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWOrdinaryTransitionRegion KWTargetEnergy KWTargetSource KWTargetFermiVolume
open KWTargetWeightedResidualPowers
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

def thinRegion (d:Data) (eta:ℝ) : Set Point :=
  {p | boundaryPoint p∈ordinaryRegion d ∧ p 3∈Ioo 0 eta}

private theorem boundary_continuous : Continuous (boundaryPoint:Point→BoundaryPoint) := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_apply _

theorem thin_measurable (d:Data) (hd:ValidData d) (eta:ℝ) :
    MeasurableSet (thinRegion d eta) :=
  ((ordinary_compact d hd).measurableSet.preimage boundary_continuous.measurable).inter
    (measurableSet_Ioo.preimage (continuous_apply 3).measurable)

private def factor (L eta nu beta:ℝ) : Fin 4→ℝ→ℝ :=
  ![(Icc (-L) L).indicator (fun _:ℝ=>1),
    (Icc (-L) L).indicator (fun _:ℝ=>1),
    (Icc (-L) L).indicator (fun _:ℝ=>1),
    (Ioo 0 eta).indicator (ordinarySquared nu beta)]

private theorem factor_integrable (L eta nu beta:ℝ) (heta:0<eta)
    (hgap:3/2+nu<beta) : Integrable (fun p:Point=>∏i:Fin 4,factor L eta nu beta i (p i)) := by
  apply Integrable.fintype_prod
  intro i
  fin_cases i
  · exact (continuousOn_const.integrableOn_Icc (μ:=volume)).integrable_indicator measurableSet_Icc
  · exact (continuousOn_const.integrableOn_Icc (μ:=volume)).integrable_indicator measurableSet_Icc
  · exact (continuousOn_const.integrableOn_Icc (μ:=volume)).integrable_indicator measurableSet_Icc
  · exact ((ordinary_integrability_iff nu beta eta heta).mpr hgap).integrable_indicator measurableSet_Ioo

/-- The one-dimensional threshold is lifted to literal four-coordinate
volume over the actual compact ordinary region. -/
theorem thin_majorant_integrable (d:Data) (hd:ValidData d) (nu beta eta:ℝ)
    (heta:0<eta) (hgap:3/2+nu<beta) :
    IntegrableOn (fun p:Point=>ordinarySquared nu beta (p 3)) (thinRegion d eta) halfSpaceMeasure := by
  obtain ⟨L,hL⟩:=(ordinary_compact d hd).exists_bound_of_continuousOn continuousOn_id
  have hh : IntegrableOn (fun p:Point=>ordinarySquared nu beta (p 3)) (thinRegion d eta) volume := by
    apply (factor_integrable L eta nu beta heta hgap).integrableOn.congr_fun ?_ (thin_measurable d hd eta)
    intro p hp
    have hx (i:Fin 3) : boundaryPoint p i∈Icc (-L) L :=
      abs_le.mp ((norm_le_pi_norm (boundaryPoint p) i).trans (hL _ hp.1))
    have h0:p 0∈Icc (-L) L:=hx 0
    have h1:p 1∈Icc (-L) L:=hx 1
    have h2:p 2∈Icc (-L) L:=hx 2
    simp [factor,Fin.prod_univ_four,indicator_of_mem,h0,h1,h2,hp.2]
  exact hh.mono_measure (show halfSpaceMeasure≤volume from Measure.restrict_le_self)

private theorem compact_reference (d:Data) (hd:ValidData d) (eta:ℝ) :
    IsCompact ((fun z:BoundaryPoint×ℝ=>extendPoint z.1 z.2) '' (ordinaryRegion d ×ˢ Icc 0 eta)) := by
  apply ((ordinary_compact d hd).prod isCompact_Icc).image
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun z:BoundaryPoint×ℝ=>z.1 2)
    exact (continuous_apply 2).comp continuous_fst
  · exact continuous_snd

private theorem jacobian_bound (d:Data) (hd:ValidData d) (eta:ℝ) :
    ∃J:ℝ,0≤J ∧ ∀s:Amplitude,amplitudeSize s<1 → ∀p∈thinRegion d eta,
      |(fderiv ℝ (collarMap d s) p).det|≤J := by
  let K: Set Point:=(fun z:BoundaryPoint×ℝ=>extendPoint z.1 z.2) '' (ordinaryRegion d ×ˢ Icc 0 eta)
  have hc : Continuous (fun z:Amplitude×Point=>(fderiv ℝ (collarMap d z.1) z.2).det) := by
    apply ContinuousLinearMap.continuous_det.comp
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun z:(Amplitude×Point)×Point=>collarMap d z.1.1 z.2) :=
      (KWTargetJointInverse.joint_collar_smooth d hd).comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact Continuous.fderiv hh continuous_snd (by simp)
  obtain ⟨J,hJ⟩:=((isCompact_closedBall (0:Amplitude) 1).prod (compact_reference d hd eta)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max J 0,le_max_right _ _,?_⟩
  intro s hs p hp
  have hsnorm:‖s‖≤amplitudeSize s:=by
    apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
    intro i
    fin_cases i <;> simp only [Real.norm_eq_abs,amplitudeSize]
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hsp:s∈Metric.closedBall (0:Amplitude) 1:=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hsnorm.trans hs.le
  have he:extendPoint (boundaryPoint p) (p 3)=p:=by ext i; fin_cases i <;> rfl
  have hpp:p∈K:=⟨(boundaryPoint p,p 3),⟨hp.1,hp.2.1.le,hp.2.2.le⟩,he⟩
  exact (hJ (s,p) ⟨hsp,hpp⟩).trans (le_max_left _ _)

/-- Actual change of variables on the physical image. The absolute full
four-dimensional determinant is retained, including at zero amplitude. -/
theorem thin_image_transport (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (eta:ℝ) (g:Point→ℝ≥0∞) :
    (∫⁻P in collarMap d s '' thinRegion d eta,g P ∂halfSpaceMeasure)=
      ∫⁻p in thinRegion d eta,ENNReal.ofReal |(fderiv ℝ (collarMap d s) p).det| *
        g (collarMap d s p) ∂halfSpaceMeasure := by
  have hh:thinRegion d eta⊆halfSpace:=fun _ hp=>hp.2.1
  have him:collarMap d s '' thinRegion d eta⊆halfSpace:=by
    rintro _ ⟨p,hp,rfl⟩
    change 0<collarMap d s p 3
    rw [collarMap_height]
    exact hp.2.1
  simp only [halfSpaceMeasure,Measure.restrict_restrict_of_subset him,
    Measure.restrict_restrict_of_subset hh]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (thin_measurable d hd eta)
    (fun p _=>(hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.hasFDerivWithinAt)
    hg.1.injective.injOn g

private theorem density_bound (E:Source) (p:Point) (nu beta A:ℝ)
    (hp:0<p 3) (hE:‖E p‖≤A*(p 3)^(beta-2)) :
    sourceDensity (weightedSource nu E) p≤21*A^2*ordinarySquared nu beta (p 3) := by
  have hw:0≤(weight nu (p 3))⁻¹:=inv_nonneg.mpr
    (Real.rpow_nonneg (div_nonneg hp.le (by linarith)) _)
  have hterm (row:Fin 7) (k:Fin 3) :
      (((weight nu (p 3))⁻¹)*E p row k)^2≤A^2*ordinarySquared nu beta (p 3):=by
    have he:|E p row k|≤A*(p 3)^(beta-2):=
      ((norm_le_pi_norm (E p row) k).trans (norm_le_pi_norm (E p) row)).trans hE
    have ha:|(weight nu (p 3))⁻¹*E p row k|≤
        A*((weight nu (p 3))⁻¹*(p 3)^(beta-2)):=by
      rw [abs_mul,abs_of_nonneg hw]
      calc
        _≤(weight nu (p 3))⁻¹*(A*(p 3)^(beta-2)):=mul_le_mul_of_nonneg_left he hw
        _=A*((weight nu (p 3))⁻¹*(p 3)^(beta-2)):=by ring
    simpa only [sq_abs,mul_pow,ordinarySquared] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  unfold sourceDensity weightedSource
  calc
    _≤∑row:Fin 7,∑k:Fin 3,A^2*ordinarySquared nu beta (p 3):=
      Finset.sum_le_sum (fun row _=>Finset.sum_le_sum (fun k _=>hterm row k))
    _=21*A^2*ordinarySquared nu beta (p 3):=by simp; ring

/-- A supplied ordinary pointwise estimate implies a finite weighted
integral over the actual physical collar image, uniformly in amplitude.
The integration constant and radius precede every source and amplitude.
This is an implication; construction of the pointwise bound is separate. -/
theorem weighted_integral_bound (d:Data) (hd:ValidData d)
    (nu beta eta C:ℝ) (heta:0<eta) (hgap:3/2+nu<beta) (_hC:0≤C) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho → ∀E:Source,
      (∀q∈ordinaryRegion d,∀y:ℝ,0<y→y<eta→
        ‖E (collarMap d s (extendPoint q y))‖≤C*amplitudeSize s*y^(beta-2)) →
      (∫⁻P in collarMap d s '' thinRegion d eta,
        ENNReal.ofReal (sourceDensity (weightedSource nu E) P) ∂halfSpaceMeasure)
          ≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻P in collarMap d s '' thinRegion d eta,
        ENNReal.ofReal (sourceDensity (weightedSource nu E) P) ∂halfSpaceMeasure)<⊤ := by
  obtain ⟨J,hJ,hjac⟩:=jacobian_bound d hd eta
  obtain ⟨rg,hrg,hgeo⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  let I:ℝ≥0∞:=∫⁻p in thinRegion d eta,ENNReal.ofReal (ordinarySquared nu beta (p 3)) ∂halfSpaceMeasure
  have hI:I<⊤:=(thin_majorant_integrable d hd nu beta eta heta hgap).lintegral_lt_top
  let K:ℝ:=21*J*C^2*I.toReal
  have hK:0≤K:=by dsimp [K]; positivity
  refine ⟨K,hK,min 1 rg,lt_min zero_lt_one hrg,?_⟩
  intro s hsmall E hpoint
  have hs1:amplitudeSize s<1:=hsmall.trans_le (min_le_left _ _)
  have hsg:amplitudeSize s<rg:=hsmall.trans_le (min_le_right _ _)
  have hg:ValidGeometry d s:=(hgeo s hsg).1
  have hreal (p:Point) (hp:p∈thinRegion d eta) :
      |(fderiv ℝ (collarMap d s) p).det| * sourceDensity (weightedSource nu E) (collarMap d s p)
        ≤(21*J*(C*amplitudeSize s)^2)*ordinarySquared nu beta (p 3) := by
    have he:extendPoint (boundaryPoint p) (p 3)=p:=by ext i; fin_cases i <;> rfl
    have hps:=hpoint (boundaryPoint p) hp.1 (p 3) hp.2.1 hp.2.2
    rw [he] at hps
    have hheight:collarMap d s p 3=p 3:=collarMap_height d s p
    have hdensity:=density_bound E (collarMap d s p) nu beta (C*amplitudeSize s)
      (by rw [hheight]; exact hp.2.1) (by simpa only [hheight] using hps)
    rw [hheight] at hdensity
    calc
      _≤J*(21*(C*amplitudeSize s)^2*ordinarySquared nu beta (p 3)):=
        mul_le_mul (hjac s hs1 p hp) hdensity (sourceDensity_nonneg _ _) hJ
      _=(21*J*(C*amplitudeSize s)^2)*ordinarySquared nu beta (p 3):=by ring
  have hbound : (∫⁻P in collarMap d s '' thinRegion d eta,
      ENNReal.ofReal (sourceDensity (weightedSource nu E) P) ∂halfSpaceMeasure)≤
        ENNReal.ofReal (21*J*(C*amplitudeSize s)^2)*I := by
    rw [thin_image_transport d hd s hg]
    change _≤ENNReal.ofReal (21*J*(C*amplitudeSize s)^2)*
      ∫⁻p in thinRegion d eta,ENNReal.ofReal (ordinarySquared nu beta (p 3)) ∂halfSpaceMeasure
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (thin_measurable d hd eta)] with p hp
    rw [←ENNReal.ofReal_mul (abs_nonneg _),←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hreal p hp)
  have heq:ENNReal.ofReal (21*J*(C*amplitudeSize s)^2)*I=
      ENNReal.ofReal (K*(amplitudeSize s)^2):=by
    rw [←ENNReal.ofReal_toReal hI.ne,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [K]
    ring
  rw [heq] at hbound
  exact ⟨hbound,hbound.trans_lt ENNReal.ofReal_lt_top⟩

end KWOrdinaryThinIntegral
