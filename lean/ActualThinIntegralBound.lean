import ActualThinSourceBound
import OrdinaryThinIntegral

/-! Actual weighted thin ordinary source estimate, with its pointwise premise
discharged by the literal field construction. This remains conditional on
the named scalar smoothness, equation and order-two decay hypotheses. -/
noncomputable section
namespace KWActualThinIntegralBound
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWTargetSource KWTargetEnergy KWTargetScalarResidualInput KWOrdinaryThinIntegral
open MeasureTheory
open scoped ENNReal

/-- The physical weighted squared source integral is finite and quadratic
in the amplitude, with constants fixed before all bends. No residual or
integrability bound is supplied as a hypothesis. -/
theorem actual_thin_integral_bound (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (beta nu : ℝ) (hb1 : 1<beta) (hb2 : beta<2)
    (hThin : ThinScalarJets d beta) (hgap : 3/2+nu<beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ ∃rho:ℝ,0<rho ∧ ∃K:ℝ,0≤K ∧
      ∀s:Amplitude,amplitudeSize s<rho →
        (∫⁻P in collarMap d s '' thinRegion d eta,
          ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
            ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
        (∫⁻P in collarMap d s '' thinRegion d eta,
          ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) P)
            ∂halfSpaceMeasure)<⊤ := by
  obtain ⟨eta,heta,hetaY,rp,hrp,C,hC,hpoint⟩:=
    KWActualThinSourceBound.actual_thin_source_bound d hd hs hS1 beta hb1 hb2 hThin
  obtain ⟨K,hK,ri,hri,hintegral⟩:=weighted_integral_bound d hd nu beta eta C heta hgap hC
  refine ⟨eta,heta,hetaY,min rp ri,lt_min hrp hri,K,hK,?_⟩
  intro s hsmall
  exact hintegral s (hsmall.trans_le (min_le_right _ _)) (approximationSource d s)
    (hpoint s (hsmall.trans_le (min_le_left _ _)))

end KWActualThinIntegralBound
