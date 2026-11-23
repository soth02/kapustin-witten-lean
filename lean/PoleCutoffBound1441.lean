import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace PoleCutoffBound1441
theorem geometry {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    0 < Real.sqrt (1 - R^2) ∧
    Real.sqrt (1 - R^2) < Real.sqrt (1 - R^2/4) ∧
    Real.sqrt (1 - R^2/4) < 1 := by
  have hr : 0 < R^2 := sq_pos_of_pos h0
  have hr1 : R^2 < 1 := by nlinarith
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_⟩
  have h := Real.sqrt_lt_sqrt (show 0 ≤ 1 - R^2/4 by linarith) (show 1 - R^2/4 < 1 by linarith)
  simpa using h
end PoleCutoffBound1441

namespace Input2PoleShell427

theorem pole_shell_cutoff_bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F) (q : ℝ → ℝ) {R L K : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hv : ContinuousOn v (Set.Ioo 0 1))
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (hq0 : ∀ b, b ∉ Set.Ioo (Real.sqrt (1 - R ^ 2)) (Real.sqrt (1 - R ^ 2 / 4)) → q b = 0)
    (hqb : ∀ b ∈ Set.Ioo (Real.sqrt (1 - R ^ 2)) (Real.sqrt (1 - R ^ 2 / 4)),
      |q b| ≤ L * b / (R * Real.sqrt (1 - b ^ 2))) :
    ‖∫ b, ((q b : ℝ) : ℂ) * ⟪v b, A b (v b)⟫_ℂ‖ ≤
      L * K / R * ∫ b in (Real.sqrt (1 - R ^ 2))..(Real.sqrt (1 - R ^ 2 / 4)),
        b * ‖v b‖ ^ 2 := by
  obtain ⟨ha, hac, hc⟩ := PoleCutoffBound1441.geometry hR0 hR1
  let a := Real.sqrt (1 - R^2)
  let c := Real.sqrt (1 - R^2/4)
  let S := Set.Ioo a c
  have hclosed : Set.Icc a c ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro b hb
    exact ⟨lt_of_lt_of_le ha hb.1, lt_of_le_of_lt hb.2 hc⟩
  have hopen : S ⊆ Set.Ioo (0 : ℝ) 1 := fun b hb => hclosed ⟨hb.1.le, hb.2.le⟩
  let g : ℝ → ℝ := S.indicator (fun b => L*K/R * (b * ‖v b‖^2))
  have hg : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact (((continuousOn_const.mul (continuousOn_id.mul
      ((hv.mono hclosed).norm.pow 2))).integrableOn_Icc).mono_set
        (fun b hb => ⟨hb.1.le, hb.2.le⟩))
  have hpoint : ∀ b, ‖((q b : ℝ) : ℂ) * ⟪v b, A b (v b)⟫_ℂ‖ ≤ g b := by
    intro b
    by_cases hb : b ∈ S
    · have hb01 := hopen hb
      have hs : 0 < Real.sqrt (1-b^2) := Real.sqrt_pos.2 (by nlinarith [hb01.1, hb01.2])
      have hi : ‖⟪v b, A b (v b)⟫_ℂ‖ ≤ (K * Real.sqrt (1-b^2)) * ‖v b‖^2 := by
        calc
          _ ≤ ‖v b‖ * ‖A b (v b)‖ := norm_inner_le_norm _ _
          _ ≤ ‖v b‖ * (‖A b‖ * ‖v b‖) := mul_le_mul_of_nonneg_left ((A b).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖v b‖ * ((K * Real.sqrt (1-b^2)) * ‖v b‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA b hb01) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      rw [show g b = L*K/R * (b * ‖v b‖^2) from Set.indicator_of_mem hb _, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |q b| * ((K * Real.sqrt (1-b^2)) * ‖v b‖^2) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
        _ ≤ (L*b/(R*Real.sqrt (1-b^2))) * ((K * Real.sqrt (1-b^2)) * ‖v b‖^2) :=
          mul_le_mul_of_nonneg_right (hqb b hb) (mul_nonneg (mul_nonneg hK hs.le) (sq_nonneg _))
        _ = _ := by field_simp [ne_of_gt hR0, ne_of_gt hs] <;> ring
    · rw [hq0 b hb, Complex.ofReal_zero, zero_mul, norm_zero,
        show g b = 0 from Set.indicator_of_not_mem hb _]
  calc
    _ ≤ ∫ b, g b := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpoint)
    _ = L*K/R * ∫ b in S, b * ‖v b‖^2 := by
      rw [show (∫ b, g b) = ∫ b in S, L*K/R * (b * ‖v b‖^2) from integral_indicator measurableSet_Ioo, integral_const_mul]
    _ = _ := by rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]


end Input2PoleShell427
