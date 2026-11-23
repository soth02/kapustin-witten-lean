import A3StaticInverse
import A3CarrierDifference
import A3GraphPerturbation

/-! Actual small-bend linear inverse, conditional on the explicit static
core import INV. The domain is the closed actual core graph; no nonlinear
solution, regularity, or full energy-domain equality is claimed. -/
noncomputable section
namespace KWA3BentInverse
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticGraph KWA3InverseInterface
open KWA3StaticInverse KWA3CarrierDifference KWA3GraphPerturbation

theorem bent_graph_inverse (d:Data) (hd:ValidData d) (hI:KWTargetScalarImport.I0 d)
    (nu C:ℝ) (hnu:0≤nu) (hINV:INV d hI.smooth nu C) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∃B:EnergyCarrier nu→L[ℝ]OutputL2,CoreRestriction d s nu B ∧
        ∃R:OutputL2→L[ℝ]EnergyCarrier nu,‖R‖≤2*C ∧
          (∀f:OutputL2,(R f,f-B (R f))∈closedGraph d hI.smooth nu) ∧
          (∀X:EnergyCarrier nu,∀f:OutputL2,
            (X,f-B X)∈closedGraph d hI.smooth nu → X=R f) := by
  obtain ⟨K,hK,r,hr,hB⟩:=completed_carrier_difference d hd hI
  obtain ⟨R0,hR0,hmem,hunique,_⟩:=static_graph_inverse d hI.smooth nu C hINV
  let D:ℝ:=5*(K*(1+nu))
  have hD:0≤D:=by dsimp [D];positivity
  have hC:0<C:=hINV.1
  have hden:0<2*(D*C+1):=by positivity
  refine ⟨min r (1/(2*(D*C+1))),lt_min hr (div_pos (by norm_num) hden),?_⟩
  intro s hs
  obtain ⟨B,hBn,hBrep,_⟩:=hB s (hs.trans (min_le_left _ _)) nu hnu
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize;positivity
  have hsize:amplitudeSize s*(2*(D*C+1))≤1:=
    (le_div_iff₀ hden).mp (hs.trans (min_le_right _ _))
  have hsmall:‖B‖*C≤(1:ℝ)/2:=by
    have hb:‖B‖*C≤D*amplitudeSize s*C:=
      mul_le_mul_of_nonneg_right hBn hC.le
    nlinarith
  obtain ⟨R,hR,hgraph,huniq⟩:=perturbed_inverse_exists
    (closedGraph d hI.smooth nu) R0 C hC.le hR0 hmem hunique B hsmall
  exact ⟨B,hBrep,R,hR,hgraph,huniq⟩

end KWA3BentInverse
