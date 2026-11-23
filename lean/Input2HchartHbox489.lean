import BoxSplit489
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Input2HchartHbox489

theorem hbox_of_measurable (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 1])) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
        ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) := by
  apply box_lintegral_product (fun b θ => g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])))
  apply hg.comp
  apply Continuous.measurable
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

theorem hrad_eq :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_id.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun r => sq_nonneg r)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  norm_num

end Input2HchartHbox489
