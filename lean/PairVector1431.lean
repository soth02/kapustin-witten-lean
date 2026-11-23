import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace PairVector1431Aux

/-- Pairing a fixed vector `w0` against a real multiple of `z` (real action through
`NormedSpace.complexToReal`) is multiplication by the real number cast to `ℂ`. -/
theorem inner_real_smul_right {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (w0 z : F) (r : ℝ) : ⟪w0, r • z⟫_ℂ = ((r : ℝ) : ℂ) * ⟪w0, z⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_right]

/-- The Bochner integral commutes with pairing against a fixed vector. `integral_inner`
(Mathlib.MeasureTheory.Function.L2Space) is not in the skeleton's import closure, so this uses
`ContinuousLinearMap.integral_comp_comm` applied to `innerSL ℂ w0`. -/
theorem integral_inner_left {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {g : ℝ → F} (hg : Integrable g) (w0 : F) :
    ∫ b, ⟪w0, g b⟫_ℂ = ⟪w0, ∫ b, g b⟫_ℂ :=
  (innerSL ℂ w0).integral_comp_comm hg

end PairVector1431Aux

namespace Input2WeakODE402

theorem vector_weak_of_pairing {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (y f : ℝ → F) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hy : Integrable (fun b => deriv φ b • y b))
    (hf : Integrable (fun b => φ b • f b))
    (h : ∀ w0 : F, ∫ b, (((deriv φ b : ℝ) : ℂ) * ⟪w0, y b⟫_ℂ) =
      -∫ b, (((φ b : ℝ) : ℂ) * ⟪w0, f b⟫_ℂ)) :
    ∫ b, deriv φ b • y b = -∫ b, φ b • f b := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine ext_inner_left ℂ (fun w0 => ?_)
  rw [← PairVector1431Aux.integral_inner_left hy w0, inner_neg_right,
    ← PairVector1431Aux.integral_inner_left hf w0]
  simp_rw [PairVector1431Aux.inner_real_smul_right]
  exact h w0

end Input2WeakODE402
