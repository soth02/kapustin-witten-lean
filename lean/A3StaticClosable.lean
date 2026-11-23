import A3LocalOutput
import A3StaticCore
import A3EnergyCarrier
noncomputable section
namespace KWA3StaticClosable
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWA2CoreSobolev KWRegularityImports KWCoreEnergyFinite KWA3OutputL2 KWA3StaticCore
open KWA1IntegralWeight KWA1JetCoefficients KWA3LocalOutput MeasureTheory Filter
open scoped Topology ENNReal

/-- Actual static weighted eight-row coefficients on the120 jet fiber. -/
def staticFiber (d : Data) (nu : ℝ) (p : Point) : JetValue→L[ℝ]OutputValue :=
  packMap.comp (conjugatedCoefficients nu (staticCoefficients d) p)

private theorem core_graph (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (u : Correction) (hu : Core u) :
    (fun p=>staticCoreOutput d hs nu u hu p)=ᵐ[halfSpaceMeasure]
      (fun p=>staticFiber d nu p (coreRepresentative nu u hu p)) := by
  have hH : MeasurableSet halfSpace := (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu u hu,
    coreRepresentative_represents nu u hu,ae_restrict_mem hH] with p hy hx hp
  rw [hy,hx,weighted_static_expansion d nu u hu p hp]
  rfl

/-- Every convergent actual core graph sequence satisfies the actual fiber
identity at its limit. No global static coefficient bound is assumed. -/
theorem static_graph_limit (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (u : ℕ→Correction) (hu : ∀n,Core (u n)) (X : JetL2) (f : OutputL2)
    (hX : Tendsto (fun n=>coreRepresentative nu (u n) (hu n)) atTop (𝓝 X))
    (hf : Tendsto (fun n=>staticCoreOutput d hs nu (u n) (hu n)) atTop (𝓝 f)) :
    (fun p=>f p)=ᵐ[halfSpaceMeasure] (fun p=>staticFiber d nu p (X p)) :=
  fiber_graph_limit (staticFiber d nu) _ _ X f hX hf (fun n=>core_graph d hs nu (u n) (hu n))

/-- Closability of the actual static operator on its literal weighted core.
The output limit must vanish when the120-slot energy representatives tend
to zero. This does not claim a bounded operator on the whole carrier. -/
theorem static_closable (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (u : ℕ→Correction) (hu : ∀n,Core (u n)) (f : OutputL2)
    (hX : Tendsto (fun n=>coreRepresentative nu (u n) (hu n)) atTop (𝓝 0))
    (hf : Tendsto (fun n=>staticCoreOutput d hs nu (u n) (hu n)) atTop (𝓝 f)) : f=0 :=
  fiber_graph_zero (staticFiber d nu) _ _ f hX hf (fun n=>core_graph d hs nu (u n) (hu n))

end KWA3StaticClosable
