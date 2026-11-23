import Input1DiskLocalSq052
import Input1PullbackMeasurable1552
set_option autoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1PullbackCoordL1052

theorem pullback_coordL1 (f0 : Sphere → V) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0) :
    RegularDistribution1545.CoordL1 (fun z i => ((pullback f0 z i : ℝ) : ℂ)) := by
  intro i
  have hBopen : IsOpen RegularDistribution1545.B :=
    (isOpen_lt continuous_norm continuous_const :
      IsOpen {x : RegularDistribution1545.E | ‖x‖ < 1})
  rw [locallyIntegrableOn_iff hBopen.isLocallyClosed]
  intro K hKB hK
  have hmeas : Measurable (fun z : RegularDistribution1545.E => ((pullback f0 z i : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((EuclideanSpace.proj i).continuous.measurable.comp
        (Input1PullbackMeasurable1552.measurable_pullback f0 hf0))
  have hconst : IntegrableOn (fun _ : RegularDistribution1545.E => (1 : ℝ)) K volume :=
    integrableOn_const.2 (Or.inr hK.measure_lt_top)
  have hw : IntegrableOn (fun z => (height z)⁻¹ * ‖pullback f0 z‖ ^ 2) K volume :=
    Input1DiskLocalSq052.disk_weighted_sq f0 hf0 hsq K hK hKB
  have hmaj : IntegrableOn
      (fun z => (1 : ℝ) + (height z)⁻¹ * ‖pullback f0 z‖ ^ 2) K volume :=
    hconst.add hw
  refine Integrable.mono' hmaj hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hzB : z ∈ B := hKB hz
  have hpos : 0 < height z := height_pos z hzB
  have hle1 : height z ≤ 1 := by
    unfold height
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hinv : 1 ≤ (height z)⁻¹ := (one_le_inv₀ hpos).2 hle1
  have hcoord : ‖pullback f0 z i‖ ≤ ‖pullback f0 z‖ := PiLp.norm_apply_le (pullback f0 z) i
  have hx0 : 0 ≤ ‖pullback f0 z‖ := norm_nonneg _
  have hsqle : ‖pullback f0 z‖ ^ 2 ≤ (height z)⁻¹ * ‖pullback f0 z‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hinv
  rw [Complex.norm_real]
  nlinarith [sq_nonneg (‖pullback f0 z‖ - 1)]

end Input1PullbackCoordL1052
