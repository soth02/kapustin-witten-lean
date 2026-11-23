import A3GraphContraction
import A2NonlinearRealization

/-! Conditional actual nonlinear weak existence. The forcing, quadratic and
perturbation maps are all certified constructions. The static inverse import
INV is explicit and remains unproved; no REG or target uniqueness is claimed. -/
noncomputable section
namespace KWA3WeakExistence
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3InverseInterface KWA3NonlinearSetup KWA3GraphContraction

/-- Positive uniform amplitude radius and linear correction bound for the
actual043 WeakSolution, conditional on the strong scalar package and INV.
The weight is chosen before INV, all constants, and every bend. -/
theorem conditional_weak_solution (d:Data) (hd:ValidData d) (beta nu Ci:ℝ)
    (hI:KWPackagedScalarImport.I0 d beta) (hnu:0≤nu)
    (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta)
    (hINV:INV d hI.base.smooth nu Ci) :
    ∃M:ℝ,0≤M ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ValidGeometry d s ∧ ∃X:EnergyCarrier nu,WeakSolution d nu s X ∧
        ‖X‖≤M*amplitudeSize s := by
  obtain ⟨K,hK,Cf,hCf,rd,hrd,hdata⟩:=actual_data d hd beta nu Ci hI hnu hb1 hb2 hgap hINV
  obtain ⟨rw,hrw,hw⟩:=KWA2NonlinearRealization.graph_equation_implies_weak d hd hI.base.smooth
  obtain ⟨rg,hrg,hgeo⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  have hCi:0<Ci:=hINV.1
  let r0:ℝ:=1/(4*((2*Ci)*K+1))
  have hden:0<4*((2*Ci)*K+1):=by positivity
  have hr0:0<r0:=div_pos (by norm_num) hden
  have hr0eq:r0*(4*((2*Ci)*K+1))=1:=by
    dsimp [r0]
    exact div_mul_cancel₀ _ hden.ne'
  have hsmall:(2*Ci)*K*r0≤1/4:=by nlinarith
  have hdenF:0<2*((2*Ci)*Cf+1):=by positivity
  let rf:ℝ:=r0/(2*((2*Ci)*Cf+1))
  have hrf:0<rf:=div_pos hr0 hdenF
  let rho:=min rd (min (rw/2) (min (rg/2) rf))
  have hrho:0<rho:=lt_min hrd (lt_min (by positivity) (lt_min (by positivity) hrf))
  refine ⟨4*Ci*Cf,by positivity,rho,hrho,?_⟩
  intro s hs
  have hsrd:amplitudeSize s≤rd:=hs.trans (min_le_left _ _)
  have hsrest:amplitudeSize s≤min (rw/2) (min (rg/2) rf):=hs.trans (min_le_right _ _)
  have hsrw:amplitudeSize s<rw:=lt_of_le_of_lt (hsrest.trans (min_le_left _ _)) (by linarith)
  have hsrest':amplitudeSize s≤min (rg/2) rf:=hsrest.trans (min_le_right _ _)
  have hsrg:amplitudeSize s<rg:=lt_of_le_of_lt (hsrest'.trans (min_le_left _ _)) (by linarith)
  have hsrf:amplitudeSize s≤rf:=hsrest'.trans (min_le_right _ _)
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize;positivity
  have hsF:amplitudeSize s*(2*((2*Ci)*Cf+1))≤r0:=(le_div_iff₀ hdenF).mp hsrf
  have hforcing:(2*Ci)*(Cf*amplitudeSize s)≤r0/2:=by nlinarith
  obtain ⟨P⟩:=hdata s hsrd
  obtain ⟨X,_hball,hbound,hgraph,_hunique⟩:=graph_solution P hCi.le hK r0 hr0 hsmall hforcing
  refine ⟨(hgeo s hsrg).1,X,?_,hbound⟩
  exact hw s hsrw nu P.perturbation P.perturbation_core P.quadratic P.quadratic_core
    P.forcing P.forcing_represents X hgraph

end KWA3WeakExistence
