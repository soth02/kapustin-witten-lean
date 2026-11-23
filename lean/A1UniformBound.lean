import A1BoundAssembly
import A1BackgroundGlobal

/-! All three actual inputs are substituted. No coefficient estimate remains
as a premise; the scalar background is still the explicit original I0. -/
noncomputable section
namespace KWA1UniformBound
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetScalarImport
open KWTargetBentSupport KWA1GeometryInverse KWA1BackgroundGlobal KWA1StaticBounds
open KWA1BackgroundTransport KWA1ScaledAlgebra KWA1BoundAssembly KWA1JetCoefficients
open KWAlignedAugmentedSource KWA1PullbackJets
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

theorem uniform_geometry_and_coefficients (d:Data) (hd:ValidData d) (hI:I0 d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ValidGeometry d s ∧ ∀p∈halfSpace,‖differenceCoefficients d s p‖≤K*amplitudeSize s := by
  obtain ⟨Cg,hCg,rg,hrg,hgeo⟩:=uniform_matrix_bounds d hd
  obtain ⟨Cb,hCb,rb,hrb,hbg⟩:=global_background_difference d hd hI
  obtain ⟨rv,hrv,hvalid⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨M,hM,hstatic⟩:=capped_static_bound_at d hd hI (window d) (window_compact d hd)
  let r:=min rg (min rb rv)
  have hr:0<r:=lt_min hrg (lt_min hrb hrv)
  let active:Set Point:={p | boundaryPoint p∈window d ∧ p 3≤4*d.Y}
  let C:=max Cg Cb
  have hC:0≤C:=hCg.trans (le_max_left _ _)
  have hsizes (s:Amplitude) (hs:amplitudeSize s<r):
      amplitudeSize s<rg ∧ amplitudeSize s<rb ∧ amplitudeSize s<rv :=
    ⟨hs.trans_le (min_le_left _ _),
      hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hst:∀p∈halfSpace,p∈active → ‖p 3 • correctionValue (staticBackground d) p‖≤M := by
    intro p hp ha
    simpa [norm_smul,Real.norm_of_nonneg hp.le] using hstatic p ha.1 hp ha.2
  have hfin:∀s:Amplitude,amplitudeSize s<r → ∀p∈halfSpace,
      ‖jacobian (alignment d s) p-1‖≤C*amplitudeSize s ∧
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s p)-1‖≤C*amplitudeSize s ∧
      ‖p 3 • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)‖≤C*amplitudeSize s ∧
      ‖p 3 • correctionValue (approximation d s) (alignment d s p)-
        p 3 • correctionValue (staticBackground d) p‖≤C*amplitudeSize s := by
    intro s hs p hp
    obtain ⟨hJ,hK,hD⟩:=hgeo s (hsizes s hs).1 p hp
    have hB:=hbg s (hsizes s hs).2.1 p hp
    rw [smul_sub] at hB
    have ha:0≤amplitudeSize s:=by unfold amplitudeSize;positivity
    have hgC:Cg*amplitudeSize s≤C*amplitudeSize s:=mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    have hbC:Cb*amplitudeSize s≤C*amplitudeSize s:=mul_le_mul_of_nonneg_right (le_max_right _ _) ha
    exact ⟨hJ.trans hgC,hK.trans hgC,hD.trans hgC,hB.trans hbC⟩
  have hout:∀s:Amplitude,amplitudeSize s<r → ∀p∈halfSpace,p∉active →
      actualInput d s p=referenceInput d p := by
    intro s hs p _ ha
    have hv:ValidGeometry d s:=(hvalid s (hsizes s hs).2.2).1
    have ho:boundaryPoint p∉window d ∨ 4*d.Y<p 3 := by
      by_cases hw:boundaryPoint p∈window d
      · exact Or.inr (lt_of_not_ge (fun hy=>ha ⟨hw,hy⟩))
      · exact Or.inl hw
    have hm:=matrixJet_outside d hd s hv p ho
    have hJ:=congrArg Prod.fst hm
    have hK:=congrArg (fun z:Mat×Mat×(Fin 4→Mat)=>z.2.1) hm
    have hD:=congrArg (fun z:Mat×Mat×(Fin 4→Mat)=>z.2.2) hm
    have hB:=physical_background_outside d hd s hv p (ho.imp_right le_of_lt)
    simp only [matrixJet,Prod.fst,Prod.snd] at hJ hK hD
    simp only [actualInput,referenceInput,hJ,hK,hD,hB]
  obtain ⟨K,hK,rho,hrho,hrr,hbound⟩:=actual_coefficient_bound d active M C r hM hC hr hst hfin hout
  refine ⟨K,hK,rho/2,by positivity,?_⟩
  intro s hs
  have hs':amplitudeSize s<rho:=lt_of_le_of_lt hs (by linarith)
  exact ⟨(hvalid s (hsizes s (hs'.trans_le hrr)).2.2).1,hbound s hs'⟩

/-- The requested quantifier order, with nonnegative constant and a strictly
positive radius, and the closed small-amplitude ball. -/
theorem uniform_bound (d:Data) (hd:ValidData d) (hI:I0 d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∀p∈halfSpace,‖differenceCoefficients d s p‖≤K*amplitudeSize s := by
  obtain ⟨K,hK,r,hr,h⟩:=uniform_geometry_and_coefficients d hd hI
  exact ⟨K,hK,r,hr,fun s hs=>(h s hs).2⟩

/-- The045 actual integral consumer is now instantiated by the proved
geometry and background estimates. This is a core bound, not an inverse. -/
theorem weighted_core_bound (d:Data) (hd:ValidData d) (hI:I0 d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∀nu:ℝ,0≤nu → ∀u:Correction,KWA2CoreSobolev.Core u →
        KWQuadraticEnergy.sourceNorm (KWWeightedAugmentedSource.weightedOutput nu
          (KWA1IntegralBound.operatorDifference d s u))≤
          ENNReal.ofReal (5*(K*(1+nu))*amplitudeSize s)*KWTargetEnergy.weightedEnergy nu u ∧
        KWQuadraticEnergy.sourceNorm (KWWeightedAugmentedSource.weightedOutput nu
          (KWA1IntegralBound.operatorDifference d s u))<⊤ := by
  obtain ⟨K,hK,r,hr,h⟩:=uniform_geometry_and_coefficients d hd hI
  refine ⟨K,hK,r,hr,?_⟩
  intro s hs nu hnu u hu
  exact KWA1IntegralWeight.actual_weighted_from_unweighted d s nu K hnu hK
    (differenceCoefficients d s) (KWA1ActualCoefficients.coefficient_expansion d s (h s hs).1)
    (h s hs).2 u hu

end KWA1UniformBound
