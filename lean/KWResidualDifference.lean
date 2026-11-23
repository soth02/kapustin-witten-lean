import KWGlobalStaticGraph
import A3ActualDifferenceGraph

noncomputable section
open Set MeasureTheory Filter KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA3EnergyCarrier KWA3StaticGraph KWA3StaticCore KWA3ActualCarrier KWA3OutputL2
open KWA3ActualCarrierLinear KWA3SmoothCoreTools KWA3ActualDifference KWA3ActualQuadratic
open KWA1JetCoefficients KWA1Operator KWAlignedAugmentedSource KWWeightedAugmentedSource
open KWA1IntegralBound
open KWA2AlignedQuadratic KWA3SmoothDecomposition KWRegularityImports
open scoped ENNReal
namespace KWNonlinearStability

theorem residual_sub (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
    ValidGeometry d s ∧ ∀ u v : Correction, SmoothCorrection u → SmoothCorrection v →
    ∀ p ∈ halfSpace, residual d 0 s u p - residual d 0 s v p =
      staticLinear d (u-v) p + operatorDifference d s (u-v) p +
        (alignedQuadratic d s u p - alignedQuadratic d s v p) := by
  obtain ⟨a,ha,decomp⟩ := small_smooth_decomposition d hd hs
  obtain ⟨b,hb,geo⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min a b,lt_min ha hb,fun s h => ?_⟩
  have hga := (geo s (h.trans_le (min_le_right _ _))).1
  have hh := decomp s (h.trans_le (min_le_left _ _)) 0
  refine ⟨hga,fun u v hu hv p hp => ?_⟩
  rw [hh u hu p hp,hh v hv p hp]
  simp only [KWA3NormIntegrals.weightedOutput_zero,operatorDifference,Pi.sub_apply,
    aligned_linear_sub d s hga u v hu hv p hp]
  abel

/-- The eight-row residual difference itself has an L² representative;
the individual source norms never enter the difference graph. -/
theorem represented (d : Data) (hs : ScalarData d) (s : Amplitude) (hg : ValidGeometry d s)
    (D : EnergyCarrier 0 →L[ℝ] OutputL2) (hD : KWA3CarrierDifference.CoreRestriction d s 0 D)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s 0 Q)
    (u v : Correction) (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (fu : FiniteEnergy u) (fv : FiniteEnergy v)
    (he : ∀ p ∈ halfSpace, residual d 0 s u p - residual d 0 s v p =
      staticLinear d (u-v) p + operatorDifference d s (u-v) p +
        (alignedQuadratic d s u p - alignedQuadratic d s v p)) :
    let X := actualCarrier u hu fu
    let Y := actualCarrier v hv fv
    ∃ S : OutputL2, (X-Y,S) ∈ closedGraph d hs.1 0 ∧
      RepresentsOutput (fun p => residual d 0 s u p - residual d 0 s v p)
        (S + D (X-Y) + (Q X X-Q Y Y)) := by
  let X := actualCarrier u hu fu
  let Y := actualCarrier v hv fv
  have h := smooth_sub u v hu hv
  have f := finiteEnergy_sub u v hu hv fu fv
  let S := toOutputL2 (staticLinear d (u-v)) (static_output d hs (u-v) h f)
  have hg' : (X-Y,S) ∈ closedGraph d hs.1 0 := by
    simpa only [S,X,Y,← actualCarrier_sub] using static_graph d hs (u-v) h f
  refine ⟨S,hg',?_⟩
  have hS := toOutputL2_represents (staticLinear d (u-v)) (static_output d hs (u-v) h f)
  have hD' := actual_difference_represents d s hg D hD (u-v) h f
  rw [actualCarrier_sub] at hD'
  have hU := actual_quadratic_represents d s hg Q hQ u hu fu
  have hV := actual_quadratic_represents d s hg Q hQ v hv fv
  simp only [KWA3NormIntegrals.weightedOutput_zero] at hU hV
  filter_upwards [hS,hD',hU,hV,ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet,
    Lp.coeFn_add S (D (X-Y)), Lp.coeFn_sub (Q X X) (Q Y Y),
    Lp.coeFn_add (S+D (X-Y)) (Q X X-Q Y Y)] with p hS hD' hU hV hp ha hb hc
  change (S+D (X-Y)+(Q X X-Q Y Y)) p = pack _
  rw [hc,Pi.add_apply,ha,Pi.add_apply,hb,Pi.sub_apply]
  change S p + (D (X-Y)) p + ((Q X X) p-(Q Y Y) p) = pack _
  rw [show S p = _ from hS,show (D (X-Y)) p = _ from hD',
    show (Q X X) p = _ from hU,show (Q Y Y) p = _ from hV,he p hp]
  rfl

end KWNonlinearStability
