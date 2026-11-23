import A3SmoothGraphDomain
import A3EndStaticCoefficient
import ScalarGradientDischarge
import ActualScalarSchauder

noncomputable section
open Set MeasureTheory Filter KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA3EnergyCarrier KWA3StaticGraph KWA3StaticCore KWA3SmoothGraphDomain KWA3ActualCarrier KWA3OutputL2
open KWA1JetCoefficients KWA1ScaledAlgebra KWA1ScaledPolynomial KWA1ActualCoefficients KWA1Operator
open KWAlignedAugmentedSource KWA2CoreSobolev KWA3SmoothEnergyRepresentative KWA3EndStaticCoefficient
open KWRegularityImports
open scoped ContDiff ENNReal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace KWNonlinearStability

/-- One uniform bound for the entire static eight-row matrix on energy jets,
including all derivative symbols and the height-rescaled zeroth order term. -/
theorem coefficients_bounded (d : Data) (hs : ScalarData d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ halfSpace, ‖packMap.comp (staticCoefficients d p)‖ ≤ B := by
  obtain ⟨G,hG,hg⟩ := KWScalarGradientDischarge.scaledScalarGradient_of_schauder d
    hs.1 hs.2.1 hs.2.2.1 KWActualScalarSchauder.actual_classical_scalar_schauder
  obtain ⟨M,_,hm⟩ := hs.2.2.1
  let A := fun b : KWA1ScaledAlgebra.Background => packMap.comp (evaluate (1,1,0,b))
  have ha : Continuous A := by
    exact continuous_const.clm_comp (evaluate_smooth.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : KWA1ScaledAlgebra.Background) (G+Real.exp M)).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun p hp => ?_⟩
  rw [static_scaled_map]
  apply (hB _ _).trans (le_max_left _ _)
  simpa only [Metric.mem_closedBall,dist_zero_right] using global_static_field_explicit d G M hG hg hm p hp

/-- A smooth finite-energy physical field has genuine static output in L².
The unweighted graph membership no longer requires a field-specific output premise. -/
theorem static_output (d : Data) (hs : ScalarData d) (u : Correction)
    (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure := by
  obtain ⟨B,_,bound⟩ := coefficients_bounded d hs
  let A := fun p => packMap.comp (staticCoefficients d p)
  have hc : ContinuousOn A halfSpace := continuousOn_const.clm_comp (static_coefficients_continuous d hs.1)
  have hH : MeasurableSet halfSpace := (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hj := unweighted_energyJet_memLp u hu hf
  have hm : MemLp (fun p => A p (energyJet 0 u p)) 2 halfSpaceMeasure := by
    apply hj.of_le_mul
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hc.aestronglyMeasurable hH).prodMk hj.1)
    · filter_upwards [self_mem_ae_restrict hH] with p hp
      exact ((A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound p hp) (norm_nonneg _))
  apply hm.ae_eq
  filter_upwards [self_mem_ae_restrict hH] with p hp
  rw [actual_static_coefficients d u p hp]
  rfl

theorem static_graph (d : Data) (hs : ScalarData d) (u : Correction)
    (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    (actualCarrier u hu hf, toOutputL2 (staticLinear d u) (static_output d hs u hu hf)) ∈
      closedGraph d hs.1 0 :=
  actualCarrier_graph d hs.1 u hu hf (static_output d hs u hu hf)

end KWNonlinearStability
