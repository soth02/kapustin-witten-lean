import Definitions608R277
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Pointwise Convolution
namespace Input2InteriorConvolutionTests061
open KWSeamm280 KWSzaHtail258

theorem convolution_test603_of_essential_support
    (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (K : Set X3) (hK : IsCompact K)
    (hgK : ∀ᵐ x ∂(volume : Measure X3), x ∉ K → g x = 0)
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoc : HasCompactSupport rho)
    (hpos : K + tsupport rho ⊆ {x : X3 | 0 < x 2}) :
    let v : X3 → CValue :=
      fun x => ∫ y, rho y • g (x - y) ∂(volume : Measure X3)
    KWHx608.Test603 v ∧ tsupport v ⊆ K + tsupport rho := by
  change KWHx608.Test603 (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ∧
    tsupport (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ K + tsupport rho
  have hsmooth : ContDiff ℝ ∞ (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hrhoc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hrho
      (hg.locallyIntegrable (by norm_num))
  let gK : X3 → CValue := K.indicator g
  have hrep : g =ᵐ[(volume : Measure X3)] gK := by
    filter_upwards [hgK] with x hx
    by_cases h : x ∈ K
    · simp only [gK, Set.indicator_of_mem h]
    · simp only [gK, Set.indicator_of_not_mem h, hx h]
  have heq : rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure X3)] g =
      rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure X3)] gK :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl hrep
  have hsK : Function.support gK ⊆ K := by
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_not_mem h g)
  have hc : IsCompact (K + tsupport rho) := hK.add hrhoc
  have hs : Function.support (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      K + tsupport rho := by
    rw [heq]
    exact (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      (Set.add_subset_add hsK subset_closure)
  have hts : tsupport (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      K + tsupport rho := closure_minimal hs hc.isClosed
  exact ⟨⟨hsmooth, hc.of_isClosed_subset isClosed_closure hts, hts.trans hpos⟩, hts⟩

end Input2InteriorConvolutionTests061
