import A3ActualDifference
import A3ActualQuadratic
import A3ActualCarrierLinear
import A3SmoothGraphDomain
import A3SmoothDecomposition
import A3DifferenceOutput

noncomputable section
namespace KWA3ActualDifferenceGraph
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3ActualCarrier KWA3ActualCarrierLinear
open KWA3SmoothCoreTools KWA3ActualDifference KWA3ActualQuadratic KWA3DifferenceOutput
open KWA1Operator KWA1JetCoefficients KWA2AlignedQuadratic
open KWA1IntegralBound
open KWA3StaticGraph KWA3SmoothGraphDomain MeasureTheory Filter Set

/-- Derive actual static-output integrability from the subtracted equations
and the represented A1/A2 maps, before invoking graph approximation. -/
theorem difference_source_represents (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (D : EnergyCarrier 0 →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s 0 D)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s 0 Q)
    (u v : Correction) (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (hfu : FiniteEnergy u) (hfv : FiniteEnergy v)
    (heq : ∀ p ∈ halfSpace, staticLinear d (u-v) p =
      -operatorDifference d s (u-v) p - (alignedQuadratic d s u p-alignedQuadratic d s v p)) :
    RepresentsOutput (staticLinear d (u-v))
      (differenceOutput (D (actualCarrier u hu hfu-actualCarrier v hv hfv))
        (Q (actualCarrier u hu hfu) (actualCarrier u hu hfu))
        (Q (actualCarrier v hv hfv) (actualCarrier v hv hfv))) := by
  let X := actualCarrier u hu hfu
  let Y := actualCarrier v hv hfv
  have hd := actual_difference_represents d s hg D hD (u-v) (smooth_sub u v hu hv)
    (finiteEnergy_sub u v hu hv hfu hfv)
  rw [actualCarrier_sub] at hd
  have hqu := actual_quadratic_represents d s hg Q hQ u hu hfu
  have hqv := actual_quadratic_represents d s hg Q hQ v hv hfv
  simp only [KWA3NormIntegrals.weightedOutput_zero] at hqu hqv
  filter_upwards [hd,hqu,hqv,ae_restrict_mem halfSpace_open.measurableSet,
    Lp.coeFn_neg (D (X-Y)),Lp.coeFn_sub (Q X X) (Q Y Y),
    Lp.coeFn_sub (-D (X-Y)) (Q X X-Q Y Y)] with p hd hqu hqv hp hn hs ht
  change (-D (X-Y)-(Q X X-Q Y Y)) p = _
  rw [ht,Pi.sub_apply,hn,hs,Pi.neg_apply,Pi.sub_apply]
  rw [hd,hqu,hqv,heq p hp]
  rfl

theorem actual_difference_graph (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s)
    (D : EnergyCarrier 0 →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s 0 D)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s 0 Q)
    (u v : Correction) (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (hfu : FiniteEnergy u) (hfv : FiniteEnergy v)
    (heq : ∀ p ∈ halfSpace, staticLinear d (u-v) p =
      -operatorDifference d s (u-v) p - (alignedQuadratic d s u p-alignedQuadratic d s v p)) :
    (actualCarrier u hu hfu-actualCarrier v hv hfv,
      -D (actualCarrier u hu hfu-actualCarrier v hv hfv)-
        (Q (actualCarrier u hu hfu) (actualCarrier u hu hfu)-
          Q (actualCarrier v hv hfv) (actualCarrier v hv hfv))) ∈ closedGraph d hs 0 := by
  have hrep := difference_source_represents d s hg D hD Q hQ u v hu hv hfu hfv heq
  have hm := KWA3ActualOutputLimit.represented_memLp _ _ hrep
  have hg' := actualCarrier_graph d hs (u-v) (smooth_sub u v hu hv)
    (finiteEnergy_sub u v hu hv hfu hfv) hm
  have hid : hm.toLp (fun p => pack (staticLinear d (u-v) p)) =
      differenceOutput (D (actualCarrier u hu hfu-actualCarrier v hv hfv))
        (Q (actualCarrier u hu hfu) (actualCarrier u hu hfu))
        (Q (actualCarrier v hv hfv) (actualCarrier v hv hfv)) := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans hrep.symm
  simpa only [actualCarrier_sub u v hu hv hfu hfv,hid,differenceOutput] using hg'

end KWA3ActualDifferenceGraph
