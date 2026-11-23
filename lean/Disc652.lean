import Volume652
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set
namespace KWVolume652

noncomputable def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 1)).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

theorem line_measurePreserving : MeasurePreserving lineEquiv :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 1))

theorem line_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |lineEquiv x| := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

theorem line_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (ball 0 r) = 2*r := by
  have he : lineEquiv ⁻¹' (ball (0:ℝ) r) = ball 0 r := by
    ext x
    simp [mem_ball, dist_zero_right, line_norm, Real.norm_eq_abs]
  have hm := congrArg (fun m : Measure ℝ => m (ball (0:ℝ) r)) line_measurePreserving.map_eq
  change (Measure.map lineEquiv volume) (ball (0:ℝ) r) = volume (ball (0:ℝ) r) at hm
  rw [Measure.map_apply lineEquiv.measurable measurableSet_ball] at hm
  rw [he] at hm
  have hreal := congrArg ENNReal.toReal hm
  simpa [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)] using hreal

theorem sqrt_zero_outside (t : ℝ) (ht : t ∉ Ioo (-1:ℝ) 1) : Real.sqrt (1-t^2) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht <;> nlinarith

theorem disc_volume : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = Real.pi := by
  rw [volume_slice 1]
  simp_rw [line_ball_volume _ (Real.sqrt_nonneg _)]
  rw [integral_const_mul]
  have hrestrict : (∫ t : ℝ, Real.sqrt (1-t^2)) = ∫ t in Ioo (-1:ℝ) 1, Real.sqrt (1-t^2) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => sqrt_zero_outside t ht)
  rw [hrestrict, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_sqrt_one_sub_sq]
  ring

theorem disc_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 r) = r^2 * Real.pi := by
  unfold Measure.real
  rw [Measure.addHaar_ball volume 0 hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [finrank_euclideanSpace_fin]
  exact congrArg (fun v : ℝ => r^2*v) disc_volume

theorem ball_volume : (volume : Measure KWP7Ball459.Space).real (ball 0 1) = 4*Real.pi/3 := by
  rw [volume_slice 2]
  simp_rw [disc_ball_volume _ (Real.sqrt_nonneg _)]
  have he : (fun t : ℝ => Real.sqrt (1-t^2)^2 * Real.pi) =
      (Ioo (-1:ℝ) 1).indicator (fun t => (1-t^2)*Real.pi) := by
    funext t
    by_cases ht : t ∈ Ioo (-1:ℝ) 1
    · rw [indicator_of_mem ht, Real.sq_sqrt]
      rcases ht with ⟨hl,hu⟩
      nlinarith
    · rw [indicator_of_not_mem ht, sqrt_zero_outside t ht]
      simp
  rw [he, integral_indicator measurableSet_Ioo, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have hi1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume (-1) 1 := continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => t^2) volume (-1) 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, integral_pow]
  norm_num
  ring

end KWVolume652
