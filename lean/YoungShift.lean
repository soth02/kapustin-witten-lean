import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory
namespace Input2YoungShift575

theorem pointwise_young {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : ‖u‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖u - (1 / 2 : ℝ) • v‖ ^ 2 +
      (3 / 4 : ℝ) * ‖v‖ ^ 2 := by
  have ht := norm_add_le (u - (1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)
  rw [sub_add_cancel, norm_smul] at ht
  norm_num at ht
  have ha := norm_nonneg u
  have hb := norm_nonneg (u - (1 / 2 : ℝ) • v)
  have hc := norm_nonneg v
  nlinarith [sq_nonneg (‖u - (1 / 2 : ℝ) • v‖ - ‖v‖)]

theorem young_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F ψ : ℝ → E)
    (hF : Integrable (fun b => ‖F b‖ ^ 2)) (hψ : Integrable (fun b => ‖ψ b‖ ^ 2))
    (hFψ : Integrable (fun b => ‖F b - (1 / 2 : ℝ) • ψ b‖ ^ 2))
    (h : (9 / 4 : ℝ) * (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖F b‖ ^ 2) :
    (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖F b - (1 / 2 : ℝ) • ψ b‖ ^ 2 := by
  have hi := setIntegral_mono_on (s := Set.Ioo (0 : ℝ) 1) hF.integrableOn
    ((hFψ.const_mul (3 / 2 : ℝ)).add (hψ.const_mul (3 / 4 : ℝ))).integrableOn
    measurableSet_Ioo (fun b _ => pointwise_young (F b) (ψ b))
  change (∫ b in Set.Ioo (0 : ℝ) 1, ‖F b‖ ^ 2) ≤
    ∫ b in Set.Ioo (0 : ℝ) 1,
      (3 / 2 : ℝ) * ‖F b - (1 / 2 : ℝ) • ψ b‖ ^ 2 + (3 / 4 : ℝ) * ‖ψ b‖ ^ 2 at hi
  rw [integral_add (hFψ.integrableOn.const_mul _) (hψ.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul] at hi
  linarith

end Input2YoungShift575
