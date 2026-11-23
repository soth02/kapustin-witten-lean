import A1JetCoefficients

/-! The actual aligned operator difference realizes the concrete coefficient
map. Uniform small-amplitude bounds on that map are a separate obligation. -/
noncomputable section
namespace KWA1ActualCoefficients
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator
open KWA1LocalRows KWRegularityImports KWA1PullbackJets KWA1JetCoefficients KWA1IntegralBound
open KWStaticKWReconstruction (derivatives)
open scoped ContDiff

theorem actual_aligned_coefficients (d:Data) (s:Amplitude) (hg:ValidGeometry d s)
    (u:Correction) (p:Point) (hp:p∈halfSpace)
    (ha:DifferentiableAt ℝ u.1 p) (hb:DifferentiableAt ℝ u.2 p) :
    alignedLinear d s u p=alignedCoefficients d s p (energyJet 0 u p) := by
  let F:=alignment d s
  let H:=Function.invFun F
  have hinv:H (F p)=p:=Function.leftInverse_invFun hg.2.1.injective p
  have hH:ContDiff ℝ (∞:WithTop ℕ∞) H:=hg.2.2.2.2.2.1
  have ha':DifferentiableAt ℝ u.1 (H (F p)):=by simpa [hinv] using ha
  have hb':DifferentiableAt ℝ u.2 (H (F p)):=by simpa [hinv] using hb
  have hda:=pullback_jets H hH u.1 (F p) ha'
  have hdb:=pullback_jets H hH u.2 (F p) hb'
  have href:=actual_referenceData u p hp
  change pullbackValue (jacobian F p)
      (rows (correctionValue (approximation d s) (F p))
        ((oneFormPullback H u.1 (F p),oneFormPullback H u.2 (F p)),
          (derivatives (oneFormPullback H u.1) (F p),
            derivatives (oneFormPullback H u.2) (F p)))) = _
  change _=pullbackValue (jacobian F p)
    (rows (correctionValue (approximation d s) (F p))
      (pulledData (jacobian H (F p)) (jacobianJet H (F p))
        (referenceData (p 3) (energyJet 0 u p))))
  rw [href,pullback_value,pullback_value,hda,hdb,hinv]
  rfl

theorem actual_static_coefficients (d:Data) (u:Correction) (p:Point)
    (hp:p∈halfSpace) :
    staticLinear d u p=staticCoefficients d p (energyJet 0 u p) := by
  change _=rows (correctionValue (staticBackground d) p)
    (referenceData (p 3) (energyJet 0 u p))
  rw [actual_referenceData u p hp]
  rfl

/-- The previous coefficient interface is now instantiated for the actual
nonzero-bend operator from ValidGeometry alone. There is no coefficient
expansion, source estimate, or field-jet identity among the hypotheses. -/
theorem coefficient_expansion (d:Data) (s:Amplitude) (hg:ValidGeometry d s) :
    CoefficientExpansion d s 0 (differenceCoefficients d s) := by
  intro u hu p hp
  have hs:DifferentiableAt ℝ (correctionValue u) p:=hu.1.differentiable (by simp) p
  have ha:DifferentiableAt ℝ u.1 p:=hs.fst
  have hb:DifferentiableAt ℝ u.2 p:=hs.snd
  have hw:weightedOutput 0 (operatorDifference d s u) p=operatorDifference d s u p:=by
    simp [weightedOutput,KWTargetEnergy.weight]
  rw [hw]
  change alignedLinear d s u p-staticLinear d u p=_
  rw [actual_aligned_coefficients d s hg u p hp ha hb,actual_static_coefficients d u p hp]
  rfl

/-- Weight differentiation is inherited from045; it is not a second
unproved expansion assumption. The norm bound is deliberately absent. -/
theorem weighted_coefficient_expansion (d:Data) (s:Amplitude) (hg:ValidGeometry d s)
    (nu:ℝ) :
    CoefficientExpansion d s nu
      (KWA1IntegralWeight.conjugatedCoefficients nu (differenceCoefficients d s)) :=
  KWA1IntegralWeight.coefficientExpansion_weighted d s nu
    (differenceCoefficients d s) (coefficient_expansion d s hg)

end KWA1ActualCoefficients
