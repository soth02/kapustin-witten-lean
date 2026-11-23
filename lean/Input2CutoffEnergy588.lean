import Input2LogCutoffSlope578
import Input2AnnulusEnergy584
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

open MeasureTheory Metric
open scoped BigOperators

namespace Input2CutoffEnergy588

/-- Pointwise energy bound (informative control (ii)): at every ambient point the
coordinate squared-gradient sum of `χ j` is at most `3 C^2 / J^2` times the
HD1B-SPHERE integrand at `J = j + 1`. -/
theorem pointwise_energy (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (C : ℝ) (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C)
    (h1 : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0)
    (hflat : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      (x 0 ^ 2 + x 1 ^ 2 < Real.exp (-(4 * ((j : ℝ) + 1))) ∨
        Real.exp (-(2 * ((j : ℝ) + 1))) < x 0 ^ 2 + x 1 ^ 2) →
      fderiv ℝ (χ j) x = 0)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, ENNReal.ofReal
        (|fderiv ℝ (χ j) x ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2)) ≤
      ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2) *
        Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
            Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 ∧
              x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * ((j : ℝ) + 1)))}
          (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2))) x := by
  by_cases hA : Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 ∧
      x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * ((j : ℝ) + 1)))
  · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin 3) |
        Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 ∧
          x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * ((j : ℝ) + 1)))} from hA)]
    have hJ : 0 < (j : ℝ) + 1 := by positivity
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_lt_of_le (Real.exp_pos _) hA.1
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hK : 0 ≤ 3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 := by positivity
    have key : ∀ i : Fin 3,
        |fderiv ℝ (χ j) x ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2 ≤
          C ^ 2 / (((j : ℝ) + 1) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
      intro i
      have hd := Input2LogCutoffSlope578.log_cutoff_slope χ hχ C hC h1 j x i hA.1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [div_pow, mul_pow, Real.sq_sqrt hs.le] at h2
      exact h2
    rw [← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (∑ i : Fin 3,
          |fderiv ℝ (χ j) x ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2)
          ≤ ∑ _i : Fin 3, C ^ 2 / (((j : ℝ) + 1) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) :=
            Finset.sum_le_sum (fun i _ => key i)
      _ = 3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 * (1 / (x 0 ^ 2 + x 1 ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rw [mul_one_div, div_div, mul_div_assoc']
  · have hout : x 0 ^ 2 + x 1 ^ 2 < Real.exp (-(4 * ((j : ℝ) + 1))) ∨
        Real.exp (-(2 * ((j : ℝ) + 1))) < x 0 ^ 2 + x 1 ^ 2 := by
      rcases not_and_or.1 hA with h | h
      · exact Or.inl (lt_of_not_le h)
      · exact Or.inr (lt_of_not_le h)
    have h0 := hflat j x hout
    simp [h0]

theorem cutoff_energy (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (C : ℝ) (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C)
    (h1 : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0)
    (hflat : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      (x 0 ^ 2 + x 1 ^ 2 < Real.exp (-(4 * ((j : ℝ) + 1))) ∨
        Real.exp (-(2 * ((j : ℝ) + 1))) < x 0 ^ 2 + x 1 ^ 2) →
      fderiv ℝ (χ j) x = 0)
    (h1d : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ 1 →
      ∫⁻ b in Set.Ioo (0 : ℝ) 1,
          Set.indicator {b : ℝ | ε₁ ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ ε₂}
            (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b ≤
        ENNReal.ofReal (Real.log (2 * ε₂ / ε₁)))
    (j : ℕ) :
    ∫⁻ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∑ i : Fin 3, ENNReal.ofReal
          (|fderiv ℝ (χ j) (n : EuclideanSpace ℝ (Fin 3))
            ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) ≤
      ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
        (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2))) := by
  have hJ : 0 < (j : ℝ) + 1 := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hK : 0 ≤ 3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 := by positivity
  calc
    _ ≤ ∫⁻ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2) *
            Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
                Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 ∧
                  x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * ((j : ℝ) + 1)))}
              (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2)))
              (n : EuclideanSpace ℝ (Fin 3))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
            {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) :=
        lintegral_mono (fun n => pointwise_energy χ hχ C hC h1 hflat j
          (n : EuclideanSpace ℝ (Fin 3)))
    _ = ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2) *
          ∫⁻ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
                Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 ∧
                  x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * ((j : ℝ) + 1)))}
              (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2)))
              (n : EuclideanSpace ℝ (Fin 3))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
            {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)) :=
        mul_le_mul_left' (Input2AnnulusEnergy584.annulus_energy h1d ((j : ℝ) + 1) hJ) _
    _ = ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
          (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2))) :=
        (ENNReal.ofReal_mul hK).symm

end Input2CutoffEnergy588
