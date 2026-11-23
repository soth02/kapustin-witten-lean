import A3ActualCarrier
import A3CutoffOutputConvergence
import A3StaticGraph

noncomputable section
namespace KWA3SmoothGraphDomain
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3ActualCarrier KWA3CutoffBounds KWA3CutoffOutputConvergence
open KWA3OutputL2 KWA3StaticCore KWA3StaticGraph KWA3EnergyCarrier KWA3NormIntegrals
open KWA1Operator MeasureTheory Filter Set
open scoped Topology ENNReal

theorem cutoff_staticOutputs_tendsto (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u)
    (hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure) :
    Tendsto (fun n => staticCoreOutput d hs 0 (cutField u n) (cutField_core u hu n))
      atTop (𝓝 (hF.toLp (fun p => pack (staticLinear d u p)))) := by
  have hFn n : MemLp (fun p => pack (staticLinear d (cutField u n) p)) 2 halfSpaceMeasure := by
    simpa only [weightedOutput_zero] using static_output_memLp d hs 0 _ (cutField_core u hu n)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n p => pack (staticLinear d (cutField u n) p)) hFn
    (fun p => pack (staticLinear d u p)) hF).mpr (output_error_tendsto d u hu hf hF)
  have he n : (hFn n).toLp (fun p => pack (staticLinear d (cutField u n) p))=
      staticCoreOutput d hs 0 (cutField u n) (cutField_core u hu n) := by
    apply Lp.ext
    filter_upwards [(hFn n).coeFn_toLp,
      staticCoreOutput_represents d hs 0 _ (cutField_core u hu n)] with p hp hq
    simp only [weightedOutput_zero] at hq
    exact hp.trans hq.symm
  simpa only [he] using ht

/-- The same explicit compact sequence converges in both graph coordinates. -/
theorem cutoff_graph_tendsto (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u)
    (hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure) :
    Tendsto (fun n => (coreElement 0 (cutField u n) (cutField_core u hu n),
      staticCoreOutput d hs 0 (cutField u n) (cutField_core u hu n)))
      atTop (𝓝 (actualCarrier u hu hf,hF.toLp (fun p => pack (staticLinear d u p)))) :=
  (cutoff_coreElements_tendsto u hu hf).prodMk_nhds (cutoff_staticOutputs_tendsto d hs u hu hf hF)

/-- Smooth finite-energy fields with actual L0 output in L2 belong to the
existing closed core graph. Graph membership is a conclusion. Output L2
membership is explicit and still must be derived for physical competitors. -/
theorem actualCarrier_graph (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u)
    (hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure) :
    (actualCarrier u hu hf,hF.toLp (fun p => pack (staticLinear d u p))) ∈ closedGraph d hs 0 :=
  (closed_graph d hs 0).mem_of_tendsto (cutoff_graph_tendsto d hs u hu hf hF)
    (Filter.Eventually.of_forall (fun n => core_pair_mem d hs 0 _ (cutField_core u hu n)))

end KWA3SmoothGraphDomain
