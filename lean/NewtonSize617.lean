import Potential459
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KWNewtonSize122
open KWP7Ball459

/-- Radial kernel ‖w‖⁻¹ cut off to the unit ball (owned helper, noncomputable). -/
noncomputable def G (w : Space) : ℝ := (Metric.ball (0 : Space) 1).indicator (fun w => ‖w‖⁻¹) w

theorem G_eq (w : Space) : G w = (Set.Iio (1 : ℝ)).indicator (fun y => y⁻¹) ‖w‖ := by
  simp only [G, Set.indicator, mem_ball_zero_iff, Set.mem_Iio]

theorem radial_half :
    ∫ y in Set.Ioi (0 : ℝ), y ^ 2 • (Set.Iio (1 : ℝ)).indicator (fun y => y⁻¹) y = 1 / 2 := by
  have h1 : Set.EqOn (fun y : ℝ => y ^ 2 • (Set.Iio (1 : ℝ)).indicator (fun y => y⁻¹) y)
      (fun y => (Set.Iio (1 : ℝ)).indicator (fun y => y) y) (Set.Ioi 0) := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    by_cases h : y < 1
    · simp only [Set.indicator, Set.mem_Iio, if_pos h, smul_eq_mul]
      rw [pow_two, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
    · simp [Set.indicator, h]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem vol_ball_one : (volume : Measure Space).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

theorem G_integral : ∫ w, G w = 2 * Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (fun y : ℝ => (Set.Iio (1 : ℝ)).indicator (fun y => y⁻¹) y)
  have hdim : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have h31 : (3 : ℕ) - 1 = 2 := rfl
  rw [hdim, h31, vol_ball_one, radial_half] at h
  calc ∫ w, G w = ∫ w : Space, (Set.Iio (1 : ℝ)).indicator (fun y => y⁻¹) ‖w‖ := by
        congr 1; funext w; exact G_eq w
    _ = _ := h
    _ = 2 * Real.pi := by simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

theorem G_integrable : Integrable G := by
  by_contra hn
  have h0 := integral_undef hn
  have h2 := G_integral
  have hp := Real.pi_pos
  linarith

theorem k_ball (x : Space) :
    IntegrableOn (fun z : Space => ‖x - z‖⁻¹) (Metric.ball x 1) ∧
    ∫ z in Metric.ball x 1, ‖x - z‖⁻¹ = 2 * Real.pi := by
  have hEq : (Metric.ball x 1).indicator (fun z : Space => ‖x - z‖⁻¹) = fun z => G (z - x) := by
    funext z
    simp only [G, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev x z]
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball, hEq]
    exact G_integrable.comp_sub_right x
  · rw [← integral_indicator measurableSet_ball]
    simp only [hEq]
    have h := integral_add_left_eq_self (μ := (volume : Measure Space)) (fun z : Space => G (z - x)) x
    simp only [add_sub_cancel_left] at h
    rw [← h]
    exact G_integral

theorem k_B (x : Space) :
    IntegrableOn (fun z : Space => ‖x - z‖⁻¹) (Metric.ball 0 1) ∧
    ∫ z in Metric.ball (0 : Space) 1, ‖x - z‖⁻¹ ≤ 2 * Real.pi := by
  obtain ⟨hkB', hint⟩ := k_ball x
  have hkm : Measurable (fun z : Space => ‖x - z‖⁻¹) :=
    ((measurable_const.sub measurable_id).norm).inv
  have hBm : MeasurableSet (Metric.ball (0 : Space) 1) := measurableSet_ball
  have hB'm : MeasurableSet (Metric.ball x 1) := measurableSet_ball
  have hBfin : (volume : Measure Space) (Metric.ball 0 1) < ⊤ := measure_ball_lt_top
  have hB'fin : (volume : Measure Space) (Metric.ball x 1) < ⊤ := measure_ball_lt_top
  have hAm : MeasurableSet (Metric.ball (0 : Space) 1 \ Metric.ball x 1) := hBm.diff hB'm
  have hDm : MeasurableSet (Metric.ball x 1 \ Metric.ball (0 : Space) 1) := hB'm.diff hBm
  have hAfin : (volume : Measure Space) (Metric.ball (0 : Space) 1 \ Metric.ball x 1) < ⊤ :=
    (measure_mono Set.diff_subset).trans_lt hBfin
  have hDfin : (volume : Measure Space) (Metric.ball x 1 \ Metric.ball (0 : Space) 1) < ⊤ :=
    (measure_mono Set.diff_subset).trans_lt hB'fin
  -- on A = B \ B' the kernel is at most 1
  have hA_le : ∀ z ∈ Metric.ball (0 : Space) 1 \ Metric.ball x 1, ‖x - z‖⁻¹ ≤ (1 : ℝ) := by
    intro z hz
    have h1 : 1 ≤ ‖x - z‖ := by
      have h := hz.2
      simp only [Metric.mem_ball, not_lt, dist_eq_norm] at h
      rwa [norm_sub_rev] at h
    simpa using inv_anti₀ one_pos h1
  have hkA : IntegrableOn (fun z : Space => ‖x - z‖⁻¹)
      (Metric.ball (0 : Space) 1 \ Metric.ball x 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) hAfin.ne hkm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    exact hA_le z hz
  have hkB : IntegrableOn (fun z : Space => ‖x - z‖⁻¹) (Metric.ball 0 1) := by
    have hsplit : Metric.ball (0 : Space) 1 =
        (Metric.ball (0 : Space) 1 ∩ Metric.ball x 1) ∪ (Metric.ball (0 : Space) 1 \ Metric.ball x 1) :=
      (Set.inter_union_diff _ _).symm
    rw [hsplit]
    exact (hkB'.mono_set Set.inter_subset_right).union hkA
  -- on D = B' \ B the kernel is at least 1 away from the null singleton {x}
  have hD_ge : ∀ᵐ z ∂((volume : Measure Space).restrict (Metric.ball x 1 \ Metric.ball (0 : Space) 1)),
      (fun _ : Space => (1 : ℝ)) z ≤ (fun z : Space => ‖x - z‖⁻¹) z := by
    have hx : ∀ᵐ z ∂(volume : Measure Space), z ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
      exact measure_singleton x
    filter_upwards [ae_restrict_mem hDm, ae_restrict_of_ae hx] with z hz hzx
    have hlt : ‖x - z‖ < 1 := by
      have h := hz.1
      simp only [Metric.mem_ball, dist_eq_norm] at h
      rwa [norm_sub_rev] at h
    have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
    simpa using inv_anti₀ hpos hlt.le
  have hA : ∫ z in Metric.ball (0 : Space) 1 \ Metric.ball x 1, ‖x - z‖⁻¹ ≤
      ∫ z in Metric.ball (0 : Space) 1 \ Metric.ball x 1, (1 : ℝ) :=
    setIntegral_mono_ae_restrict hkA (integrableOn_const.2 (Or.inr hAfin))
      (ae_restrict_of_forall_mem hAm hA_le)
  have hD : ∫ z in Metric.ball x 1 \ Metric.ball (0 : Space) 1, (1 : ℝ) ≤
      ∫ z in Metric.ball x 1 \ Metric.ball (0 : Space) 1, ‖x - z‖⁻¹ :=
    setIntegral_mono_ae_restrict (integrableOn_const.2 (Or.inr hDfin))
      (hkB'.mono_set Set.diff_subset) hD_ge
  have hvol : (volume : Measure Space) (Metric.ball (0 : Space) 1 \ Metric.ball x 1) =
      (volume : Measure Space) (Metric.ball x 1 \ Metric.ball (0 : Space) 1) := by
    rw [← Set.diff_self_inter,
      measure_diff Set.inter_subset_left (hBm.inter hB'm).nullMeasurableSet
        ((measure_mono Set.inter_subset_left).trans_lt hBfin).ne,
      ← Set.diff_self_inter (s := Metric.ball x 1),
      measure_diff Set.inter_subset_left (hB'm.inter hBm).nullMeasurableSet
        ((measure_mono Set.inter_subset_left).trans_lt hB'fin).ne,
      Set.inter_comm (Metric.ball x 1), EuclideanSpace.volume_ball_fin_three,
      EuclideanSpace.volume_ball_fin_three]
  have hvolr : (volume : Measure Space).real (Metric.ball (0 : Space) 1 \ Metric.ball x 1) =
      (volume : Measure Space).real (Metric.ball x 1 \ Metric.ball (0 : Space) 1) := by
    simp only [measureReal_def, hvol]
  have hsB := integral_inter_add_diff hB'm hkB
  have hsB' := integral_inter_add_diff hBm hkB'
  rw [Set.inter_comm (Metric.ball x 1)] at hsB'
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hA hD
  refine ⟨hkB, ?_⟩
  linarith

/-- The 610 PROOF R6 leaf, verbatim type (conjunct (c) of NewtonPotentialProp). -/
theorem newton_size
    (f : KWP7Ball459.Space → ℝ) (M0 M2 : ℝ)
    (hd : KWP7Ball459.BallData f 0 1 M0 M2) :
    ∀ x ∈ Metric.closedBall (0 : KWP7Ball459.Space) 1,
      |KWP7Ball459.newton f x| ≤ M2 / 2 := by
  intro x _
  rcases hd with ⟨U, hU, hBU, hf, hM0, hM2, hb0, hb2⟩
  obtain ⟨hkB, hkle⟩ := k_B x
  have hmaj : Integrable (fun z : Space => M2 / (4 * Real.pi) * ‖x - z‖⁻¹)
      ((volume : Measure Space).restrict (Metric.ball (0 : Space) 1)) := hkB.const_mul _
  have hle : ∀ᵐ z ∂((volume : Measure Space).restrict (Metric.ball (0 : Space) 1)),
      ‖KWP7Ball459.lap f z / (4 * Real.pi * ‖x - z‖)‖ ≤ M2 / (4 * Real.pi) * ‖x - z‖⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hg : |KWP7Ball459.lap f z| ≤ M2 := hb2 z (Metric.ball_subset_closedBall hz)
    have hden : 0 ≤ 4 * Real.pi * ‖x - z‖ := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden]
    calc |KWP7Ball459.lap f z| / (4 * Real.pi * ‖x - z‖)
        ≤ M2 / (4 * Real.pi * ‖x - z‖) := div_le_div_of_nonneg_right hg hden
      _ = M2 / (4 * Real.pi) * ‖x - z‖⁻¹ := by ring
  have hmain := norm_integral_le_of_norm_le hmaj hle
  rw [integral_const_mul] at hmain
  have hc : 0 ≤ M2 / (4 * Real.pi) := div_nonneg hM2 (by positivity)
  rw [KWP7Ball459.newton, abs_neg, ← Real.norm_eq_abs]
  calc _ ≤ _ := hmain
    _ ≤ M2 / (4 * Real.pi) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hkle hc
    _ = M2 / 2 := by
      have hp := Real.pi_pos.ne'
      field_simp
      ring

end KWNewtonSize122
