import A3BentInverse
import A2CompletedForcing
import A2CompletedQuadratic

/-! The inputs to contraction are constructed from the actual KW maps.
Every field below records its literal core/graph meaning. INV remains a
named unproved input of the construction, not an instance supplied here. -/
noncomputable section
namespace KWA3NonlinearSetup
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticGraph KWA3InverseInterface

structure RealizedData (d:Data) (hs:ScalarSmooth d) (s:Amplitude) (nu K Cf Ci:ℝ) where
  perturbation : EnergyCarrier nu→L[ℝ]OutputL2
  quadratic : EnergyCarrier nu→L[ℝ]EnergyCarrier nu→L[ℝ]OutputL2
  forcing : OutputL2
  inverse : OutputL2→L[ℝ]EnergyCarrier nu
  perturbation_core : KWA3CarrierDifference.CoreRestriction d s nu perturbation
  quadratic_core : KWA2CompletedQuadratic.CoreRestriction d s nu quadratic
  forcing_represents : RepresentsOutput (residual d nu s 0) forcing
  quadratic_bound : ‖quadratic‖≤K
  forcing_bound : ‖forcing‖≤Cf*amplitudeSize s
  inverse_bound : ‖inverse‖≤2*Ci
  inverse_graph : ∀f:OutputL2,(inverse f,f-perturbation (inverse f))∈closedGraph d hs nu
  inverse_unique : ∀X:EnergyCarrier nu,∀f:OutputL2,
    (X,f-perturbation X)∈closedGraph d hs nu → X=inverse f

/-- Geometry, the strong scalar package and explicit INV produce every
actual forcing/operator input, uniformly before choosing the bend. -/
theorem actual_data (d:Data) (hd:ValidData d) (beta nu Ci:ℝ)
    (hI:KWPackagedScalarImport.I0 d beta) (hnu:0≤nu)
    (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta)
    (hINV:INV d hI.base.smooth nu Ci) :
    ∃K:ℝ,0≤K ∧ ∃Cf:ℝ,0≤Cf ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,
      amplitudeSize s≤rho → Nonempty (RealizedData d hI.base.smooth s nu K Cf Ci) := by
  obtain ⟨K,hK,rq,hrq,hq⟩:=KWA2CompletedQuadratic.completed_quadratic d hd
  obtain ⟨Cf,hCf,rf,hrf,hf⟩:=KWA2CompletedForcing.completed_forcing d hd beta nu hI hnu hb1 hb2 hgap
  obtain ⟨ri,hri,hi⟩:=KWA3BentInverse.bent_graph_inverse d hd hI.base nu Ci hnu hINV
  refine ⟨K,hK,Cf,hCf,min rq (min rf ri),lt_min hrq (lt_min hrf hri),?_⟩
  intro s hs
  obtain ⟨Q,hQ,hQcore,_⟩:=hq s (hs.trans (min_le_left _ _)) nu hnu
  obtain ⟨F,hFrep,hF⟩:=hf s ((hs.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨D,hD,R,hR,hRg,hRu⟩:=hi s ((hs.trans (min_le_right _ _)).trans (min_le_right _ _))
  exact ⟨⟨D,Q,F,R,hD,hQcore,hFrep,hQ,hF,hR,hRg,hRu⟩⟩

end KWA3NonlinearSetup
