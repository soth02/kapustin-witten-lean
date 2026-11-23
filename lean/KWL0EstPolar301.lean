import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory
namespace KWL0EstPolar

abbrev Sp := EuclideanSpace ℝ (Fin 3)

theorem vol_ball_one : (volume : Measure Sp).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Translated polar formula in ℝ³ (Mathlib `integral_fun_norm_addHaar`, dim 3). -/
theorem radial (k : ℝ → ℝ) (a : Sp) :
    ∫ y : Sp, k ‖y - a‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * k r := by
  have h := integral_fun_norm_addHaar (volume : Measure Sp) k
  have hdim : Module.finrank ℝ Sp = 3 := finrank_euclideanSpace_fin
  have h31 : (3 : ℕ) - 1 = 2 := rfl
  rw [hdim, h31, vol_ball_one] at h
  have ht := integral_sub_right_eq_self (μ := (volume : Measure Sp)) (fun y : Sp => k ‖y‖) a
  simp only at ht
  rw [ht, h]
  simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

/-- A function with positive Bochner integral is integrable. -/
theorem integrable_of_pos (F : Sp → ℝ) (hpos : 0 < ∫ y, F y) : Integrable F := by
  by_contra hn
  rw [integral_undef hn] at hpos
  exact lt_irrefl _ hpos

theorem radial1 (R : ℝ) (hR : 0 < R) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (Set.Iio R).indicator (fun r => r⁻¹) r = R ^ 2 / 2 := by
  have h1 : Set.EqOn (fun r : ℝ => r ^ 2 * (Set.Iio R).indicator (fun r => r⁻¹) r)
      (fun r => (Set.Iio R).indicator (fun r => r) r) (Set.Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    by_cases h : r < R
    · simp only [Set.indicator, Set.mem_Iio, if_pos h]
      field_simp; ring
    · simp [Set.indicator, h]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_id]
  ring

theorem radial2 (R : ℝ) (hR : 0 < R) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (Set.Iio R).indicator (fun r => (r ^ 2)⁻¹) r = R := by
  have h1 : Set.EqOn (fun r : ℝ => r ^ 2 * (Set.Iio R).indicator (fun r => (r ^ 2)⁻¹) r)
      (fun r => (Set.Iio R).indicator (fun _ => (1 : ℝ)) r) (Set.Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    by_cases h : r < R
    · simp only [Set.indicator, Set.mem_Iio, if_pos h]
      field_simp
    · simp [Set.indicator, h]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  simp

theorem radial4 (R : ℝ) (hR : 0 < R) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (Set.Ici R).indicator (fun r => (r ^ 4)⁻¹) r = R⁻¹ := by
  have h1 : Set.EqOn (fun r : ℝ => r ^ 2 * (Set.Ici R).indicator (fun r => (r ^ 4)⁻¹) r)
      (fun r => (Set.Ici R).indicator (fun r => r ^ (-2 : ℝ)) r) (Set.Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    by_cases h : R ≤ r
    · simp only [Set.indicator, Set.mem_Ici, if_pos h]
      rw [Real.rpow_neg (le_of_lt hr), Real.rpow_two]
      field_simp; ring
    · simp [Set.indicator, h]
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ici R = Set.Ici R :=
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hR)
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ici,
    hsub, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  have : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [this, Real.rpow_neg_one]
  ring

/-- (P1) -/
theorem P1 (a : Sp) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun y => ‖y - a‖⁻¹) (Metric.ball a R) ∧
      ∫ y in Metric.ball a R, ‖y - a‖⁻¹ = 2 * Real.pi * R ^ 2 := by
  have hEq : (Metric.ball a R).indicator (fun y : Sp => ‖y - a‖⁻¹) =
      fun y => (Set.Iio R).indicator (fun r => r⁻¹) ‖y - a‖ := by
    funext y; simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, Set.mem_Iio]
  have hval : ∫ y : Sp, (Set.Iio R).indicator (fun r => r⁻¹) ‖y - a‖ = 2 * Real.pi * R ^ 2 := by
    rw [radial, radial1 R hR]; ring
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_ball, hEq]
    exact integrable_of_pos _ (by rw [hval]; positivity)
  · rw [← integral_indicator measurableSet_ball, hEq, hval]

/-- (P2) -/
theorem P2 (a : Sp) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun y => (‖y - a‖ ^ 2)⁻¹) (Metric.ball a R) ∧
      ∫ y in Metric.ball a R, (‖y - a‖ ^ 2)⁻¹ = 4 * Real.pi * R := by
  have hEq : (Metric.ball a R).indicator (fun y : Sp => (‖y - a‖ ^ 2)⁻¹) =
      fun y => (Set.Iio R).indicator (fun r => (r ^ 2)⁻¹) ‖y - a‖ := by
    funext y; simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, Set.mem_Iio]
  have hval : ∫ y : Sp, (Set.Iio R).indicator (fun r => (r ^ 2)⁻¹) ‖y - a‖ = 4 * Real.pi * R := by
    rw [radial, radial2 R hR]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_ball, hEq]
    exact integrable_of_pos _ (by rw [hval]; positivity)
  · rw [← integral_indicator measurableSet_ball, hEq, hval]

/-- (P3) -/
theorem P3 (a : Sp) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun y => (‖y - a‖ ^ 4)⁻¹) {y | R ≤ ‖y - a‖} ∧
      ∫ y in {y | R ≤ ‖y - a‖}, (‖y - a‖ ^ 4)⁻¹ = 4 * Real.pi / R := by
  have hm : MeasurableSet {y : Sp | R ≤ ‖y - a‖} :=
    measurableSet_le measurable_const (measurable_id.sub_const a).norm
  have hEq : {y : Sp | R ≤ ‖y - a‖}.indicator (fun y : Sp => (‖y - a‖ ^ 4)⁻¹) =
      fun y => (Set.Ici R).indicator (fun r => (r ^ 4)⁻¹) ‖y - a‖ := by
    funext y; simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_Ici]
  have hval : ∫ y : Sp, (Set.Ici R).indicator (fun r => (r ^ 4)⁻¹) ‖y - a‖ = 4 * Real.pi / R := by
    rw [radial, radial4 R hR]; ring
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hm, hEq]
    exact integrable_of_pos _ (by rw [hval]; positivity)
  · rw [← integral_indicator hm, hEq, hval]

/-- (P4) -/
theorem P4 (x : Sp) (ρ M : ℝ) (g : Sp → ℝ) (hg : AEStronglyMeasurable g volume)
    (hM : ∀ y, |g y| ≤ M) (hsupp : ∀ y, ρ ≤ ‖y - x‖ → g y = 0) :
    Integrable (fun y => g y * ‖x - y‖⁻¹) ∧ Integrable (fun y => g y * (‖x - y‖ ^ 2)⁻¹) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
  set R := max ρ 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hin : ∀ y, g y ≠ 0 → y ∈ Metric.ball x R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra hc
    exact hy (hsupp y (le_trans (le_max_left _ _) (not_lt.mp hc)))
  have hmeas : Measurable (fun y : Sp => ‖x - y‖) := (measurable_const.sub measurable_id).norm
  constructor
  · have hI := ((integrable_indicator_iff measurableSet_ball).mpr (P1 x R hR).1).const_mul M
    refine hI.mono' (hg.mul hmeas.inv.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, norm_sub_rev x y]
    by_cases hy : g y = 0
    · rw [hy, abs_zero, zero_mul]
      exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) _)
    · rw [Set.indicator_of_mem (hin y hy)]
      exact mul_le_mul_of_nonneg_right (hM y) (inv_nonneg.mpr (norm_nonneg _))
  · have hI := ((integrable_indicator_iff measurableSet_ball).mpr (P2 x R hR).1).const_mul M
    refine hI.mono' (hg.mul (hmeas.pow_const 2).inv.aestronglyMeasurable)
      (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_norm, norm_sub_rev x y]
    by_cases hy : g y = 0
    · rw [hy, abs_zero, zero_mul]
      exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (by positivity)) _)
    · rw [Set.indicator_of_mem (hin y hy)]
      exact mul_le_mul_of_nonneg_right (hM y) (inv_nonneg.mpr (by positivity))

/-- The planner statement of unit kernel/011/POLR, P1–P4 conjoined. -/
theorem POLR (a : Sp) (R : ℝ) (hR : 0 < R) :
    (IntegrableOn (fun y => ‖y - a‖⁻¹) (Metric.ball a R) ∧
      ∫ y in Metric.ball a R, ‖y - a‖⁻¹ = 2 * Real.pi * R ^ 2) ∧
    (IntegrableOn (fun y => (‖y - a‖ ^ 2)⁻¹) (Metric.ball a R) ∧
      ∫ y in Metric.ball a R, (‖y - a‖ ^ 2)⁻¹ = 4 * Real.pi * R) ∧
    (IntegrableOn (fun y => (‖y - a‖ ^ 4)⁻¹) {y | R ≤ ‖y - a‖} ∧
      ∫ y in {y | R ≤ ‖y - a‖}, (‖y - a‖ ^ 4)⁻¹ = 4 * Real.pi / R) ∧
    (∀ (x : Sp) (ρ M : ℝ) (g : Sp → ℝ), AEStronglyMeasurable g volume →
      (∀ y, |g y| ≤ M) → (∀ y, ρ ≤ ‖y - x‖ → g y = 0) →
      Integrable (fun y => g y * ‖x - y‖⁻¹) ∧ Integrable (fun y => g y * (‖x - y‖ ^ 2)⁻¹)) :=
  ⟨P1 a R hR, P2 a R hR, P3 a R hR, fun x ρ M g hg hM hs => P4 x ρ M g hg hM hs⟩

end KWL0EstPolar
