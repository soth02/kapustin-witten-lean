import AnalyticShapes713
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth compact exhaustion of the literal open spatial half-space.
The energy estimate is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) + 1

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

noncomputable def radialBump (n : ℕ) : ContDiffBump (0 : SpatialPoint) where
  rIn := scale n
  rOut := 2 * scale n
  rIn_pos := scale_pos n
  rIn_lt_rOut := by linarith [scale_pos n]

noncomputable def cutoff (n : ℕ) (z : SpatialPoint) : ℝ :=
  Real.smoothTransition (scale n * z 2 - 1) * radialBump n z

theorem cutoff_smooth (n : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff n) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3))).sub contDiff_const)).mul
      (radialBump n).contDiff

theorem cutoff_bounds (n : ℕ) (z : SpatialPoint) :
    0 ≤ cutoff n z ∧ cutoff n z ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (radialBump n).nonneg
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (radialBump n).nonneg
      (radialBump n).le_one

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  (radialBump n).hasCompactSupport.mul_left

theorem cutoff_tsupport (n : ℕ) : tsupport (cutoff n) ⊆ spatialH := by
  have hs : Function.support (cutoff n) ⊆ {z : SpatialPoint | (scale n)⁻¹ ≤ z 2} := by
    intro z hz
    have ht : 0 < scale n * z 2 - 1 := by
      by_contra! hh
      have hzero := Real.smoothTransition.zero_of_nonpos hh
      exact hz (by simp only [cutoff, hzero, zero_mul])
    have : 1 < scale n * z 2 := by linarith
    change (scale n)⁻¹ ≤ z 2
    simpa only [one_div] using
      (div_le_iff₀ (scale_pos n)).2 (show (1 : ℝ) ≤ z 2 * scale n by nlinarith)
  have hc : IsClosed {z : SpatialPoint | (scale n)⁻¹ ≤ z 2} :=
    isClosed_le continuous_const (continuous_apply 2)
  intro z hz
  have hh := (closure_minimal hs hc) hz
  exact lt_of_lt_of_le (inv_pos.mpr (scale_pos n)) hh

/-- Both transition pieces are exactly one once their displayed thresholds hold. -/
theorem cutoff_eq_one (n : ℕ) (z : SpatialPoint)
    (hy : 2 ≤ scale n * z 2) (hr : ‖z‖ ≤ scale n) : cutoff n z = 1 := by
  have hb : radialBump n z = 1 := (radialBump n).one_of_mem_closedBall
    (by simpa only [mem_closedBall, dist_zero_right] using hr)
  rw [cutoff, hb, mul_one]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eventually_one (z : SpatialPoint) (hz : z ∈ spatialH) :
    ∀ᶠ n : ℕ in atTop, cutoff n z = 1 := by
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (max ‖z‖ (2 / z 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : ‖z‖ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hny : 2 / z 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  apply cutoff_eq_one
  · have hdiv : 2 / z 2 ≤ scale n := by unfold scale; linarith
    exact (div_le_iff₀ hz).mp hdiv
  · unfold scale; linarith

theorem cutoff_tendsto (z : SpatialPoint) (hz : z ∈ spatialH) :
    Tendsto (fun n : ℕ => cutoff n z) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((cutoff_eventually_one z hz).mono (fun _ h => h.symm))

end KerRealSeamA1A4743
