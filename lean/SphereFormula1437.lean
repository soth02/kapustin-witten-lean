import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2Archimedes418

namespace SphereFormula1437

/-- The open parameter box `S` of the cone chart is measurable. -/
theorem measurableSet_box :
    MeasurableSet {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} := by
  have h0 : Measurable (fun y : Fin 3 → ℝ => y 0) := measurable_pi_apply 0
  have h1 : Measurable (fun y : Fin 3 → ℝ => y 1 ^ 2) := (measurable_pi_apply 1).pow_const 2
  have h2 : Measurable (fun y : Fin 3 → ℝ => y 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_lt h0 measurable_const).inter
    ((measurableSet_lt h1 measurable_const).inter
      ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))))

/-- The hemisphere chart `Phi b θ` lies on the unit sphere whenever `b ^ 2 ≤ 1`. -/
theorem chart_mem_sphere (b θ : ℝ) (hb : b ^ 2 ≤ 1) :
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b]) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hnn : 0 ≤ 1 - b ^ 2 := by linarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, mul_pow,
    Real.sq_sqrt hnn]
  linear_combination (1 - b ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Ray factorization of the cone chart: `Psi y = y 0 • Phi (y 1) (y 2)`. -/
theorem cone_chart_eq_smul (y : Fin 3 → ℝ) :
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
          y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1]) =
      y 0 • (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2), Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 1]) := by
  rw [← WithLp.equiv_symm_smul]
  congr 1
  simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_assoc]

/-- The numerical cancellation `3 * (1/3) = 1` in `ℝ≥0∞`. -/
theorem three_mul_ofReal_third : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end SphereFormula1437

theorem toSphere_lintegral_archimedes (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞)
    (hhom : ∀ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      g (r • (n : EuclideanSpace ℝ (Fin 3))) = g (n : EuclideanSpace ℝ (Fin 3)))
    (htrans : ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      3 * ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1])))
    (hbox : ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 1])) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
        ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])))
    (hrad : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3)) :
    ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) := by
  have hS := SphereFormula1437.measurableSet_box
  have key : ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1])) =
      ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 1])) := by
    refine setLIntegral_congr_fun hS (Filter.Eventually.of_forall fun y hy => ?_)
    obtain ⟨hy0, -, hy1, -, -⟩ := hy
    have hmem := SphereFormula1437.chart_mem_sphere (y 1) (y 2) hy1.le
    have hray := hhom ⟨_, hmem⟩ (y 0) hy0
    rw [SphereFormula1437.cone_chart_eq_smul y]
    exact congrArg (fun t => ENNReal.ofReal (y 0 ^ 2) * t) hray
  rw [htrans, key, hbox, hrad, ← mul_assoc, SphereFormula1437.three_mul_ofReal_third, one_mul]

end Input2Archimedes418
