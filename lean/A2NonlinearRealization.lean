import A2CompletedQuadratic
import A2ResidualDecomposition
import A3LinearRealization
import A3WeakTesting

/-! A nonlinear equation in the actual closed operator graph produces the
existing test-limit WeakSolution. The forcing must be an actual L2
representative. This theorem does not assume or prove contraction or REG. -/
noncomputable section
namespace KWA2NonlinearRealization
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWA3EnergyCarrier KWA3OutputL2 KWA3StaticGraph
open KWA3LinearRealization KWA2CoreSobolev KWA2CompletedQuadratic
open KWA2ResidualDecomposition KWA2QuadraticContinuity
open KWWeightedAugmentedSource MeasureTheory Set Filter
open scoped Topology

theorem graph_equation_implies_weak (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho → ∀nu:ℝ,
      ∀D:EnergyCarrier nu→L[ℝ]OutputL2,KWA3CarrierDifference.CoreRestriction d s nu D →
      ∀B:EnergyCarrier nu→L[ℝ]EnergyCarrier nu→L[ℝ]OutputL2,
        KWA2CompletedQuadratic.CoreRestriction d s nu B →
      ∀F:OutputL2,RepresentsOutput (residual d nu s 0) F →
      ∀X:EnergyCarrier nu,(X,(-F-B X X)-D X)∈closedGraph d hs nu →
        WeakSolution d nu s X := by
  obtain ⟨rho,hr,hdec⟩:=small_core_decomposition d hd hs
  refine ⟨rho,hr,?_⟩
  intro s hsmall nu D hD B hB F hF X hgraph
  obtain ⟨u,hu,hx,hL,hl⟩:=graph_linear_realization d hs s nu D hD X (-F-B X X) hgraph
  let V:=fun n=>coreElement nu (u n) (hu n)
  let L:=fun n=>alignedCoreOutput d hs nu D (u n) (hu n)
  let R:=fun n=>F+L n+B (V n) (V n)
  have hq:Tendsto (fun n=>B (V n) (V n)) atTop (𝓝 (B X X)):=diagonal_tendsto B V X hx
  have hr0:Tendsto R atTop (𝓝 0):=by
    have ht: Tendsto R atTop (𝓝 (F+(-F-B X X)+B X X)):=
      (tendsto_const_nhds.add hl).add hq
    have he:F+(-F-B X X)+B X X=(0:OutputL2):=by abel
    rw [he] at ht
    exact ht
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hR:∀n,RepresentsOutput (residual d nu s (u n)) (R n):=by
    intro n
    filter_upwards [hF,hL n,hB (u n) (hu n),ae_restrict_mem hH,
      Lp.coeFn_add F (L n),Lp.coeFn_add (F+L n) (B (V n) (V n))] with p hf hl' hq' hp hs1 hs2
    change (F+L n+B (V n) (V n)) p=pack (residual d nu s (u n) p)
    rw [hs2,Pi.add_apply,hs1,Pi.add_apply,hf,hl',hq',hdec s hsmall nu (u n) (hu n) p hp]
    simp only [←packMap_apply,←map_add]
  apply KWA3WeakTesting.residual_L2_implies_WeakSolution d nu s X u
    (fun n=>(V n).val) (fun n=>⟨hu n,KWCoreEnergyFinite.coreRepresentative_represents nu (u n) (hu n)⟩)
    ?_ R hR hr0
  exact (carrierInclusion nu).continuous.continuousAt.tendsto.comp hx

end KWA2NonlinearRealization
