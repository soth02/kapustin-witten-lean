import CutoffSequence743
import CutoffTail743
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology

theorem radialBump_scaled (n : ℕ) (z : SpatialPoint) :
    radialBump n z = radialBump 0 ((scale n)⁻¹ • z) := by
  rw [(radialBump n).apply, (radialBump 0).apply]
  have hr : 2 * scale n / scale n = (2 : ℝ) := by
    rw [mul_div_assoc, div_self (ne_of_gt (scale_pos n)), mul_one]
  simp only [radialBump, scale, Nat.cast_zero, zero_add] at hr ⊢
  simp only [sub_zero, inv_one, one_smul, div_one]
  rw [hr]
  simp only [mul_one]

theorem radial_fderiv_bound : ∃ B : ℝ, 0 ≤ B ∧
    ∀ z : SpatialPoint, ‖fderiv ℝ (radialBump 0) z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (HasCompactSupport.fderiv ℝ (radialBump 0).hasCompactSupport).exists_bound_of_continuous
    (((radialBump 0).contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).continuous_fderiv (by simp))
  exact ⟨max B 0, le_max_right _ _, fun z => (hB z).trans (le_max_left _ _)⟩

theorem transition_deriv_zero_left (t : ℝ) (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos hs.le
  rw [he.deriv_eq, deriv_const]

theorem transition_deriv_zero_right (t : ℝ) (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le hs.le
  rw [he.deriv_eq, deriv_const]

theorem transition_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).continuous_deriv
      (by simp)).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · rw [transition_deriv_zero_left t h0, abs_zero]
    exact le_max_right _ _
  by_cases h1 : 1 < t
  · rw [transition_deriv_zero_right t h1, abs_zero]
    exact le_max_right _ _
  exact (hB t ⟨le_of_not_gt h0, le_of_not_gt h1⟩).trans (le_max_left _ _)

/-- A fixed interior point eventually has a neighborhood on which each cutoff
is one, so its coordinate derivatives are eventually zero. -/
theorem cutoff_eventually_locally_one (z : SpatialPoint) (hz : z ∈ spatialH) :
    ∀ᶠ n : ℕ in atTop, cutoff n =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (max ‖z‖ (2 / z 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hr : ‖z‖ < scale n := by
    have := lt_of_le_of_lt (le_max_left ‖z‖ (2 / z 2)) hN
    unfold scale; linarith
  have hy : 2 < scale n * z 2 := by
    have := lt_of_le_of_lt (le_max_right ‖z‖ (2 / z 2)) hN
    have hh : 2 / z 2 < scale n := by unfold scale; linarith
    exact (div_lt_iff₀ hz).mp hh
  have hs : IsOpen {q : SpatialPoint | ‖q‖ < scale n ∧ 2 < scale n * q 2} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 2)))
  filter_upwards [hs.mem_nhds ⟨hr, hy⟩] with q hq
  exact cutoff_eq_one n q hq.2.le hq.1.le

theorem cutoff_multiplier_eventually_zero (z : SpatialPoint) (hz : z ∈ spatialH) :
    ∀ᶠ n : ℕ in atTop, cutoffMultiplier (cutoff n) z = 0 := by
  filter_upwards [cutoff_eventually_locally_one z hz] with n hn
  have hd : fderiv ℝ (cutoff n) z = 0 := by
    rw [hn.fderiv_eq, fderiv_const]
    rfl
  unfold cutoffMultiplier
  have hcoord : ∀ j : Fin 3, spatialCoordDeriv (cutoff n) z j = 0 := by
    intro j
    rw [congrFun (spatial_coord_eq_fderiv _ (cutoff_smooth n) j) z, hd]
    rfl
  simp only [hcoord, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_mul]

theorem cutoff_multiplier_continuous (n : ℕ) :
    Continuous (cutoffMultiplier (cutoff n)) := by
  have hc : ∀ j : Fin 3, Continuous (fun z => spatialCoordDeriv (cutoff n) z j) := by
    intro j
    rw [spatial_coord_eq_fderiv _ (cutoff_smooth n) j]
    exact ((cutoff_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (continuous_finset_sum _ (fun j _ => (hc j).pow 2)).mul
    ((continuous_apply (2 : Fin 3)).pow 2)

end KerRealSeamA1A4743
