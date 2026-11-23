import A3NonlinearSetup
import A3QuadraticContraction

/-! Contraction for the actual realized KW maps. Uniqueness here is for the
same completed graph equation in the stated weighted ball, not every weak
solution or the target's unweighted competitor class. -/
noncomputable section
namespace KWA3GraphContraction
open KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3StaticGraph KWA3NonlinearSetup KWA3QuadraticContraction

def GraphEquation {d:Data} {hs:ScalarSmooth d} {s:Amplitude} {nu K Cf Ci:ℝ}
    (P:RealizedData d hs s nu K Cf Ci) (X:EnergyCarrier nu) : Prop :=
  (X,(-P.forcing-P.quadratic X X)-P.perturbation X)∈closedGraph d hs nu

theorem graph_solution {d:Data} {hs:ScalarSmooth d} {s:Amplitude} {nu K Cf Ci:ℝ}
    (P:RealizedData d hs s nu K Cf Ci) (hCi:0≤Ci) (hK:0≤K)
    (r:ℝ) (hr:0<r) (hsmall:(2*Ci)*K*r≤1/4)
    (hforcing:(2*Ci)*(Cf*amplitudeSize s)≤r/2) :
    ∃X:EnergyCarrier nu,‖X‖≤r ∧ ‖X‖≤(4*Ci*Cf)*amplitudeSize s ∧
      GraphEquation P X ∧ ∀Y:EnergyCarrier nu,‖Y‖≤r → GraphEquation P Y → Y=X := by
  have hF:(2*Ci)*‖P.forcing‖≤r/2:=
    (mul_le_mul_of_nonneg_left P.forcing_bound (by positivity)).trans hforcing
  obtain ⟨X,hfix,hX,hbound,huniq⟩:=fixed_point_exists P.inverse P.quadratic P.forcing
    (2*Ci) K r (by positivity) hK hr P.inverse_bound P.quadratic_bound hsmall hF
  have he:P.inverse (-P.forcing-P.quadratic X X)=X:=hfix
  refine ⟨X,hX,?_,?_,?_⟩
  · calc
      _≤2*(2*Ci)*‖P.forcing‖:=hbound
      _≤2*(2*Ci)*(Cf*amplitudeSize s):=mul_le_mul_of_nonneg_left P.forcing_bound (by positivity)
      _=_:=by ring
  · have hg:=P.inverse_graph (-P.forcing-P.quadratic X X)
    rw [he] at hg
    exact hg
  · intro Y hY hgY
    have hYfix:=P.inverse_unique Y (-P.forcing-P.quadratic Y Y) hgY
    exact huniq Y hYfix.symm hY

end KWA3GraphContraction
