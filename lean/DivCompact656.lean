import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace DivCompact656

/-- Review probe: the producer's proposed leaf (LEAF.md, verbatim statement) from the pinned
integration-by-parts theorem with f = 1. -/
theorem integral_divergence_compact_c1
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiff ℝ 1 F) (hK : HasCompactSupport F) :
    (∫ z, ∑ i : Fin 3,
      (fderiv ℝ F z (EuclideanSpace.single i 1)) i) = (0 : ℝ) := by
  have hdiff : Differentiable ℝ F := hF.differentiable le_rfl
  have hcd : Continuous (fun z => fderiv ℝ F z) := hF.continuous_fderiv le_rfl
  have hKd : HasCompactSupport (fderiv ℝ F) := hK.fderiv (𝕜 := ℝ)
  have hint : ∀ v, Integrable (fun z => fderiv ℝ F z v) := by
    intro v
    exact (hcd.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hKd.comp_left (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
        (by simp))
  have hv : ∀ v, ∫ z, fderiv ℝ F z v = 0 := by
    intro v
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (f := fun _ : EuclideanSpace ℝ (Fin 3) => (1:ℝ)) (g := F) (v := v)
      (by simp) (by simpa using hint v)
      (by simpa using hF.continuous.integrable_of_hasCompactSupport hK)
      (differentiable_const _) hdiff
    simpa using h
  have hcoord : ∀ i : Fin 3,
      ∫ z, (fderiv ℝ F z (EuclideanSpace.single i 1)) i = 0 := by
    intro i
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint (EuclideanSpace.single i 1))
    rw [hv] at this
    simpa using this
  rw [integral_finset_sum]
  · simp [hcoord]
  · intro i _
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hint _)

end DivCompact656

#print axioms DivCompact656.integral_divergence_compact_c1
