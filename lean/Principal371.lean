import Dominated371
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace KWExh371
open KWSzaHtail258 KWSeamm280 KWPairPrincipal314

/-- The literal accepted principal body, bundled by its accepted linearity. -/
noncomputable def principalCLM (j : Fin 3) : CValue →L[ℂ] CValue :=
  LinearMap.toContinuousLinearMap
    { toFun := principal j
      map_add' := KWLeibSmul359.principal_add j
      map_smul' := KWLeibSmul359.principal_smul j }

theorem principalCLM_apply (j : Fin 3) (z : CValue) :
    principalCLM j z = principal j z := rfl

theorem principal_bound (j : Fin 3) (z : CValue) :
    ‖principal j z‖ ≤ ‖principalCLM j‖ * ‖z‖ :=
  (principalCLM j).le_opNorm z

theorem principal_zero (j : Fin 3) : principalCLM j 0 = 0 :=
  map_zero (principalCLM j)

theorem gradient_bound (t : Fin 3 → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ht : ∀ j, |t j| ≤ D) (z : CValue) :
    ‖∑ j : Fin 3, (t j : ℂ) • principal j z‖ ≤
      (D * ∑ j : Fin 3, ‖principalCLM j‖) * ‖z‖ := by
  calc
    _ ≤ ∑ j : Fin 3, ‖(t j : ℂ) • principal j z‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, D * (‖principalCLM j‖ * ‖z‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [KWLeibSmul359.cast_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (ht j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (principal_bound j z) hD)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem gradient_L2_bound (r u : Carrier muX) (t : Fin 3 → X3 → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (ht : ∀ j x, |t j x| ≤ D)
    (hr : (r : X3 → CValue) =ᵐ[muX]
      fun x => ∑ j : Fin 3, (t j x : ℂ) • principal j (u x)) :
    ‖r‖ ≤ (D * ∑ j : Fin 3, ‖principalCLM j‖) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hr] with x hx
  rw [hx]
  exact gradient_bound (fun j => t j x) D hD (fun j => ht j x) (u x)

theorem reciprocal_limit (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

end KWExh371
