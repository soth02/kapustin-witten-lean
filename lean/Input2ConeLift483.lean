import Input2ActualAngularPrincipal268
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff
namespace Input2ConeLift483

theorem cone_lift_contDiff (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (1 / 2 : ℝ) 2) :
    ContDiff ℝ ∞ (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : CValue))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Euc3) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy' : ‖y‖ < (1 / 2 : ℝ) := by simpa using hy
    have hz : χ ‖y‖ = 0 := image_eq_zero_of_nmem_tsupport (fun h => (not_le.mpr hy') (hχs h).1)
    simp [hz]
  · have hn : ContDiffAt ℝ ∞ (fun y : Euc3 => ‖y‖) x := contDiffAt_norm ℝ hx
    have hi := hn.inv (norm_ne_zero_iff.mpr hx)
    have he : (fun y : Euc3 => ((χ ‖y‖ : ℝ) : ℂ) • f (‖y‖⁻¹ • y)) =
        (fun y : Euc3 => (χ ‖y‖) • f (‖y‖⁻¹ • y)) := by
      funext y
      exact IsScalarTower.algebraMap_smul ℂ (χ ‖y‖) (f (‖y‖⁻¹ • y))
    rw [he]
    exact (hχ.contDiffAt.comp x hn).smul (hf.contDiffAt.comp x (hi.smul contDiffAt_id))

theorem cone_lift_hasCompactSupport (f : Euc3 → CValue)
    (χ : ℝ → ℝ) (hχs : tsupport χ ⊆ Set.Icc (1 / 2 : ℝ) 2) :
    HasCompactSupport (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Euc3) 2)
  intro x hx
  have hx' : ¬ ‖x‖ ≤ (2 : ℝ) := by simpa using hx
  have hz : χ ‖x‖ = 0 := image_eq_zero_of_nmem_tsupport (fun h => hx' (hχs h).2)
  simp [hz]

theorem cone_lift_apply (f : Euc3 → CValue) (χ : ℝ → ℝ) (w : Sphere3) (R : ℝ) (hR : 0 < R) :
    (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) (R • (w : Euc3)) =
      ((χ R : ℝ) : ℂ) • f (w : Euc3) := by
  have hw : ‖(w : Euc3)‖ = 1 := by simpa using w.property
  have hn : ‖R • (w : Euc3)‖ = R := by simp [norm_smul, hw, abs_of_pos hR]
  simp [hn, smul_smul, ne_of_gt hR]
end Input2ConeLift483
