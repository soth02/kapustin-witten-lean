import A3StaticGraph
import A3CarrierDifference
noncomputable section
namespace KWA3LinearRealization
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWA2CoreSobolev KWRegularityImports KWA3OutputL2 KWA3StaticCore KWA3StaticGraph
open KWA3EnergyCarrier KWA3CarrierDifference KWWeightedAugmentedSource KWA1Operator
open KWA1IntegralBound MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Actual static core output plus the uniquely specified aligned perturbation. -/
def alignedCoreOutput (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (B : EnergyCarrier nu →L[ℝ]OutputL2) (u : Correction) (hu : Core u) : OutputL2 :=
  staticCoreOutput d hs nu u hu+B (coreElement nu u hu)

theorem alignedCoreOutput_represents (d : Data) (hs : ScalarSmooth d) (s : Amplitude) (nu : ℝ)
    (B : EnergyCarrier nu →L[ℝ]OutputL2) (hB : CoreRestriction d s nu B)
    (u : Correction) (hu : Core u) :
    RepresentsOutput (weightedOutput nu (alignedLinear d s u)) (alignedCoreOutput d hs nu B u hu) := by
  filter_upwards [staticCoreOutput_represents d hs nu u hu,hB u hu,
    Lp.coeFn_add (staticCoreOutput d hs nu u hu) (B (coreElement nu u hu))] with p hS hB' hsum
  change (staticCoreOutput d hs nu u hu+B (coreElement nu u hu)) p=
    pack (weightedOutput nu (alignedLinear d s u) p)
  rw [hsum,Pi.add_apply,hS,hB']
  change packMap (weightedOutput nu (staticLinear d u) p)+
    packMap (weightedOutput nu (operatorDifference d s u) p)=_
  rw [←map_add]
  change packMap _=packMap (weightedOutput nu (alignedLinear d s u) p)
  apply congrArg packMap
  ext r k
  simp [weightedOutput,operatorDifference]
  ring

/-- The same genuine core sequence approximates the energy input and the
weighted actual aligned linear output. This is a linear graph realization,
not the nonlinear residual or the043 WeakSolution predicate. -/
theorem graph_linear_realization (d : Data) (hs : ScalarSmooth d) (s : Amplitude) (nu : ℝ)
    (B : EnergyCarrier nu →L[ℝ]OutputL2) (hB : CoreRestriction d s nu B)
    (X : EnergyCarrier nu) (f : OutputL2) (h : (X,f-B X)∈closedGraph d hs nu) :
    ∃u : ℕ→Correction, ∃hu : ∀n,Core (u n),
      Tendsto (fun n=>coreElement nu (u n) (hu n)) atTop (𝓝 X) ∧
      (∀n,RepresentsOutput (weightedOutput nu (alignedLinear d s (u n)))
        (alignedCoreOutput d hs nu B (u n) (hu n))) ∧
      Tendsto (fun n=>alignedCoreOutput d hs nu B (u n) (hu n)) atTop (𝓝 f) := by
  obtain ⟨u,hu,ht⟩ := graph_sequence d hs nu X (f-B X) h
  have hx : Tendsto (fun n=>coreElement nu (u n) (hu n)) atTop (𝓝 X) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hy : Tendsto (fun n=>staticCoreOutput d hs nu (u n) (hu n)) atTop (𝓝 (f-B X)) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hb : Tendsto (fun n=>B (coreElement nu (u n) (hu n))) atTop (𝓝 (B X)) :=
    B.continuous.continuousAt.tendsto.comp hx
  refine ⟨u,hu,hx,fun n=>alignedCoreOutput_represents d hs s nu B hB (u n) (hu n),?_⟩
  simpa only [alignedCoreOutput,sub_add_cancel] using hy.add hb

end KWA3LinearRealization
