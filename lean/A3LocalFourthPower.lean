import A3PhysicalWeakField
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace KWA3LocalFourthPower
open KWTargetPerturbation KWTargetEnergy MeasureTheory Set Filter Metric
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E]

/-- Local L4 membership gives a finite actual fourth-power integral. -/
theorem fourth_integral_finite {mu : Measure Point} {f : Point → E}
    (hf : MemLp f 4 mu) : (∫⁻ p, ‖f p‖ₑ ^ (4 : ℕ) ∂mu) < ⊤ := by
  have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (μ := mu) (f := f) (p := 4) (by norm_num) (by norm_num)).mp hf.2
  simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,
    ENNReal.rpow_natCast] using ht

/-- For a fixed L4 field, its fourth-power mass is small on sufficiently
small-measure sets. The threshold depends on the field and measure. -/
theorem fourth_integral_small_sets {mu : Measure Point} {f : Point → E}
    (hf : MemLp f 4 mu) {eta : ℝ≥0∞} (heta : 0 < eta) :
    ∃ delta : ℝ≥0∞, 0 < delta ∧ ∀ S : Set Point, mu S < delta →
      (∫⁻ p in S, ‖f p‖ₑ ^ (4 : ℕ) ∂mu) < eta :=
  exists_pos_setLIntegral_lt_of_measure_lt (fourth_integral_finite hf).ne heta.ne'

/-- Absolute continuity of the actual L4 seminorm along small-measure sets.
This has no amplitude-uniform or boundary-height conclusion. -/
theorem local_l4_tendsto_zero {mu : Measure Point} {f : Point → E}
    (hf : MemLp f 4 mu) {iota : Type*} {l : Filter iota} {S : iota → Set Point}
    (hm : Tendsto (fun i => mu (S i)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm f 4 (mu.restrict (S i))) l (𝓝 0) := by
  have ht := tendsto_setLIntegral_zero (fourth_integral_finite hf).ne hm
  have hp := (ENNReal.continuous_rpow_const (y := 1 / (4 : ℝ))).continuousAt.tendsto.comp ht
  have hz : (0 : ℝ≥0∞) ^ (1 / (4 : ℝ)) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  rw [hz] at hp
  dsimp only [Function.comp_def] at hp
  convert hp using 1
  funext i
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,ENNReal.rpow_natCast]

/-- The coordinate norm balls shrink in four-dimensional Lebesgue measure.
These are interior neighborhoods; no claim equates this norm with the
physical Euclidean energy norm. -/
theorem point_ball_volume_tendsto (p : Point) :
    Tendsto (fun r : ℝ => volume (ball p r)) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (4 : ℕ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (r ^ (4 : ℕ))) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow 4)
    simpa using (hc.tendsto (0 : ℝ)).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hfin : (volume (ball (0 : Point) 1)) ≠ ⊤ := measure_ball_lt_top.ne
  have hm := ENNReal.Tendsto.mul_const (b := volume (ball (0 : Point) 1)) hr (Or.inr hfin)
  simp only [zero_mul] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr'
  simpa only [Module.finrank_fin_fun] using (Measure.addHaar_ball (volume : Measure Point) p (le_of_lt hr')).symm

/-- Small balls stay small for every restricted half-space measure. -/
theorem restricted_ball_measure_tendsto (K : Set Point) (p : Point) :
    Tendsto (fun r : ℝ => (halfSpaceMeasure.restrict K) (ball p r))
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (point_ball_volume_tendsto p) (fun _ => zero_le _)
  intro r
  exact (Measure.restrict_le_self (μ := halfSpaceMeasure) (s := K) (ball p r)).trans
    (Measure.restrict_le_self (μ := volume) (s := halfSpace) (ball p r))

end KWA3LocalFourthPower
