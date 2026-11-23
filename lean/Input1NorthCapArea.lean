import Input1OriginalChartArea1559
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
set_option autoImplicit false
noncomputable section
open Set MeasureTheory KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547
open scoped ENNReal
namespace Input1NorthCapArea

def cap (d : ℝ) : Set Sphere := {p | 1 - d ≤ tau p}

theorem measurable_cap (d : ℝ) : MeasurableSet (cap d) :=
  measurableSet_le measurable_const continuous_tau.measurable

/-- Surface area of a cap of height d, estimated directly in the original disk chart. -/
theorem cap_area {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    area.real (cap d) ≤ 6 * Real.pi * d := by
  let D : Set E := {z | 1-d ≤ height z} ∩ B
  have hD : MeasurableSet D :=
    (measurableSet_le measurable_const continuous_height.measurable).inter
      Input1OriginalChartArea1559.measurable_B
  have hcap : cap d ⊆ diskCoordinates ⁻¹' D := by
    intro p hp
    have hp' : 1-d ≤ tau p := hp
    have hu : p ∈ upper := (show 0 < tau p by linarith)
    exact ⟨by simpa [height_diskCoordinates p hu, tau] using hp', diskCoordinates_mem_B p hu⟩
  have hball : D ⊆ Metric.ball 0 (Real.sqrt (3*d)) := by
    intro z hz
    obtain ⟨hz1,hz2⟩ := hz
    change 1-d ≤ height z at hz1
    rw [Metric.mem_ball, dist_zero_right]
    have hn : ‖z‖^2 = z 0^2 + z 1^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hsq := height_sq z hz2
    have hge := mul_self_le_mul_self (by linarith : 0 ≤ 1-d) hz1
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3*d), Real.sqrt_nonneg (3*d), norm_nonneg z, sq_nonneg d]
  have hm := Measure.map_apply (μ := area) measurable_diskCoordinates hD
  have htwo : ∀ z ∈ D, ENNReal.ofReal (height z)⁻¹ ≤ 2 := by
    intro z hz
    have h : 1-d ≤ height z := hz.1
    have hpos : 0 < height z := by linarith
    have hle : (height z)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
  have hv : area (cap d) ≤ (2 : ℝ≥0∞) * volume (Metric.ball (0:E) (Real.sqrt (3*d))) := by
    calc
      area (cap d) ≤ area (diskCoordinates ⁻¹' D) := measure_mono hcap
      _ = ∫⁻ z in D, ENNReal.ofReal (height z)⁻¹ ∂((volume : Measure E).restrict B) := by
        rw [← hm, Input1OriginalChartArea1559.original_chart_area, withDensity_apply _ hD]
      _ ≤ ∫⁻ _ in D, (2 : ℝ≥0∞) ∂((volume : Measure E).restrict B) :=
        setLIntegral_mono measurable_const htwo
      _ ≤ _ := by
        rw [setLIntegral_const, Measure.restrict_apply hD]
        exact mul_le_mul_left' (measure_mono (Set.inter_subset_left.trans hball)) _
  have hf : volume (Metric.ball (0:E) (Real.sqrt (3*d))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    rw [pow_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hf) hv
  rw [ENNReal.toReal_mul, EuclideanSpace.volume_ball_fin_two] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg (3*d)), ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.sq_sqrt (by positivity : 0 ≤ 3*d)] at h
  change (area (cap d)).toReal ≤ _
  linarith

end Input1NorthCapArea
