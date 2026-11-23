import Input2HchartMap491
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2AnnulusEnergy584

/-- Coordinate projections of `EuclideanSpace ℝ (Fin 3)` are measurable. -/
theorem measurable_coord (i : Fin 3) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 3) => x i) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- The annulus integrand on `E = ℝ³` is measurable. -/
theorem measurable_annulus (J : ℝ) :
    Measurable (Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
            Real.exp (-(4 * J)) ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * J))}
          (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2)))) := by
  have hq : Measurable (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) :=
    ((measurable_coord 0).pow_const 2).add ((measurable_coord 1).pow_const 2)
  refine Measurable.indicator ((measurable_const.div hq).ennreal_ofReal) ?_
  exact (measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const)

/-- The one-variable band integrand of `h1d` is measurable. -/
theorem measurable_band (ε₁ ε₂ : ℝ) :
    Measurable (Set.indicator {b : ℝ | ε₁ ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ ε₂}
      (fun b => ENNReal.ofReal (1 / (1 - b ^ 2)))) := by
  have hq : Measurable (fun b : ℝ => 1 - b ^ 2) := measurable_const.sub (measurable_id.pow_const 2)
  refine Measurable.indicator ((measurable_const.div hq).ennreal_ofReal) ?_
  exact (measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const)

/-- Push-forward step: the `σ₊` lower integral of `F ∘ val` equals the lower integral of `F ∘ Q` over the open
box, through the accepted `Input2HchartMap491.hchart_map`. -/
theorem sigmaPlus_lintegral_eq_box (F : EuclideanSpace ℝ (Fin 3) → ENNReal) (hF : Measurable F) :
    ∫⁻ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), F (n : EuclideanSpace ℝ (Fin 3))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        F ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) := by
  rw [← lintegral_map hF measurable_subtype_coe, ← Input2HchartMap491.hchart_map,
    lintegral_map hF Input2HchartMap491.measurable_chart_literal]

/-- The chart's cylindrical radius squared is `1 - b²` on the box (control (ii), first half). -/
theorem chart_radius_sq (b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) 0 ^ 2 +
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) 1 ^ 2 =
      1 - b ^ 2 := by
  have h : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  show (Real.sqrt (1 - b ^ 2) * Real.cos θ) ^ 2 + (Real.sqrt (1 - b ^ 2) * Real.sin θ) ^ 2 = 1 - b ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt h, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- θ-independence (control (ii)): on the box, the annulus integrand along the chart is the `h1d` band
integrand at `ε₁ = exp (-(4J))`, `ε₂ = exp (-(2J))`, evaluated at `b` alone. -/
theorem integrand_theta_indep (J b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
            Real.exp (-(4 * J)) ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * J))}
          (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2)))
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
      Set.indicator {b : ℝ | Real.exp (-(4 * J)) ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ Real.exp (-(2 * J))}
          (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b := by
  have hr := chart_radius_sq b θ hb
  simp only [Set.indicator_apply, Set.mem_setOf_eq, hr]

/-- The box integral of the chart integrand equals the box integral of the band integrand in `b`. -/
theorem box_integrand_eq (J : ℝ) :
    ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
            Real.exp (-(4 * J)) ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * J))}
          (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2)))
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        Set.indicator {b : ℝ | Real.exp (-(4 * J)) ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ Real.exp (-(2 * J))}
          (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) p.1 :=
  setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    (ae_of_all _ fun p hp => integrand_theta_indep J p.1 p.2 (Set.mem_prod.mp hp).1)

/-- Tonelli on the box for a function of `b` alone: the `θ`-measure contributes `2π`. -/
theorem box_lintegral_fst (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), G p.1 =
      (∫⁻ b in Set.Ioo (0 : ℝ) 1, G b) * ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p : ℝ × ℝ => G p.1) (hG.comp measurable_fst).aemeasurable]
  simp only [setLIntegral_const, Real.volume_Ioo, sub_zero]
  exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

/-- `log (2 e^{-2J} / e^{-4J}) = 2J + log 2`. -/
theorem log_ratio (J : ℝ) :
    Real.log (2 * Real.exp (-(2 * J)) / Real.exp (-(4 * J))) = 2 * J + Real.log 2 := by
  rw [mul_div_assoc, ← Real.exp_sub, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem annulus_energy
    (h1d : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ 1 →
      ∫⁻ b in Set.Ioo (0 : ℝ) 1,
          Set.indicator {b : ℝ | ε₁ ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ ε₂}
            (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b ≤
        ENNReal.ofReal (Real.log (2 * ε₂ / ε₁)))
    (J : ℝ) (hJ : 0 < J) :
    ∫⁻ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Set.indicator {x : EuclideanSpace ℝ (Fin 3) |
            Real.exp (-(4 * J)) ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(2 * J))}
          (fun x => ENNReal.ofReal (1 / (x 0 ^ 2 + x 1 ^ 2))) (n : EuclideanSpace ℝ (Fin 3))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) ≤
      ENNReal.ofReal (2 * Real.pi * (2 * J + Real.log 2)) := by
  rw [sigmaPlus_lintegral_eq_box _ (measurable_annulus J), box_integrand_eq J,
    box_lintegral_fst _ (measurable_band _ _)]
  have h1 := h1d (Real.exp (-(4 * J))) (Real.exp (-(2 * J))) (Real.exp_pos _)
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_one_iff.mpr (by linarith))
  refine (mul_le_mul_right' h1 _).trans (le_of_eq ?_)
  have hnn : 0 ≤ 2 * J + Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  rw [log_ratio, ← ENNReal.ofReal_mul hnn]
  congr 1
  ring

end Input2AnnulusEnergy584
