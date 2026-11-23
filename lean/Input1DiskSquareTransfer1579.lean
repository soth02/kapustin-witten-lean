import Input1OmegaCoreClosure1575
import Input1OriginalCompactSquare1561

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547

namespace Input1DiskSquareTransfer1579

/-- A smooth section (restriction of a globally `ContDiff` map) is continuous. -/
theorem continuous_of_smoothSection {f : Sphere → V} (hf : SmoothSection f) : Continuous f := by
  obtain ⟨G, hG, hGf⟩ := hf
  have hfeq : f = fun p : Sphere => G p.val := funext fun p => (hGf p).symm
  rw [hfeq]
  exact hG.continuous.comp continuous_subtype_val

/-- On the upper hemisphere, the zero-extended pullback read at the disk coordinates
recovers the section. -/
theorem pullback_diskCoordinates (f : Sphere → V) (p : Sphere) (hp : p ∈ upper) :
    pullback f (diskCoordinates p) = f p := by
  simp only [pullback, dif_pos (diskCoordinates_mem_B p hp)]
  rw [graph_diskCoordinates p hp]

/-- `area` lives on the open upper hemisphere. -/
theorem ae_area_upper : ∀ᵐ p ∂area, p ∈ upper := by
  show ∀ᵐ p ∂(roundArea.restrict upper), p ∈ upper
  exact ae_restrict_mem Input1OriginalChartArea1559.measurable_upper

/-- (1a) Integrability of the sphere pairing against a continuous compactly supported
test supported in the open upper hemisphere. -/
theorem integrable_pairing (f0 : Sphere → V) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0)
    (h : Sphere → V) (hh : Continuous h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ upper) :
    Integrable (fun p => ⟪f0 p, h p⟫_ℝ) area := by
  haveI : IsFiniteMeasure area := area_finite
  obtain ⟨C, hC⟩ := hh.bounded_above_of_compact_support hcs
  have hK : IntegrableOn (fun p => ‖f0 p‖ ^ 2) (tsupport h) area := hsq (tsupport h) hcs hsub
  have hmeas : Measurable (fun p => ⟪f0 p, h p⟫_ℝ) := continuous_inner.measurable2 hf0 hh.measurable
  have hsupp : Function.support (fun p => ⟪f0 p, h p⟫_ℝ) ⊆ tsupport h := by
    intro p hp
    apply subset_tsupport
    rw [Function.mem_support] at hp ⊢
    intro hzero
    exact hp (by rw [hzero, inner_zero_right])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hbound : Integrable (fun p => |C| * (1 + ‖f0 p‖ ^ 2)) (area.restrict (tsupport h)) :=
    ((integrable_const (1 : ℝ)).add hK).const_mul |C|
  refine hbound.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  have hn : 0 ≤ ‖f0 p‖ := norm_nonneg _
  have hhC : ‖h p‖ ≤ |C| := (hC p).trans (le_abs_self C)
  have h1 : ‖f0 p‖ ≤ 1 + ‖f0 p‖ ^ 2 := by nlinarith [sq_nonneg (‖f0 p‖ - 1)]
  calc |⟪f0 p, h p⟫_ℝ| ≤ ‖f0 p‖ * ‖h p‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f0 p‖ * |C| := mul_le_mul_of_nonneg_left hhC hn
    _ = |C| * ‖f0 p‖ := mul_comm _ _
    _ ≤ |C| * (1 + ‖f0 p‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

/-- (1) Sphere pairing equals the density-weighted disk pairing of the SAME
unweighted zero-extended pullbacks. -/
theorem sphere_pairing_disk (f0 : Sphere → V) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0)
    (h : Sphere → V) (hh : Continuous h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ upper) :
    Integrable (fun p => ⟪f0 p, h p⟫_ℝ) area ∧
      (∫ p : Sphere, ⟪f0 p, h p⟫_ℝ ∂area) =
        ∫ z in B, (height z)⁻¹ * ⟪pullback f0 z, pullback h z⟫_ℝ := by
  refine ⟨integrable_pairing f0 hf0 hsq h hh hcs hsub, ?_⟩
  have hg : Measurable (fun z => ⟪pullback f0 z, pullback h z⟫_ℝ) :=
    continuous_inner.measurable2 (Input1PullbackMeasurable1552.measurable_pullback f0 hf0)
      (Input1PullbackMeasurable1552.measurable_pullback h hh.measurable)
  have hdens : Measurable (fun z : E => ENNReal.ofReal ((height z)⁻¹)) :=
    (continuous_height.measurable.inv).ennreal_ofReal
  calc (∫ p : Sphere, ⟪f0 p, h p⟫_ℝ ∂area)
      = ∫ p : Sphere, ⟪pullback f0 (diskCoordinates p), pullback h (diskCoordinates p)⟫_ℝ
          ∂area := by
        apply integral_congr_ae
        filter_upwards [ae_area_upper] with p hp
        rw [pullback_diskCoordinates f0 p hp, pullback_diskCoordinates h p hp]
    _ = ∫ z, ⟪pullback f0 z, pullback h z⟫_ℝ ∂(Measure.map diskCoordinates area) :=
        (integral_map measurable_diskCoordinates.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z, ⟪pullback f0 z, pullback h z⟫_ℝ ∂(((volume : Measure E).restrict B).withDensity
          (fun z => ENNReal.ofReal ((height z)⁻¹))) := by
        rw [Input1OriginalChartArea1559.original_chart_area]
    _ = ∫ z in B, (ENNReal.ofReal ((height z)⁻¹)).toReal • ⟪pullback f0 z, pullback h z⟫_ℝ :=
        integral_withDensity_eq_integral_toReal_smul hdens
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = ∫ z in B, (height z)⁻¹ * ⟪pullback f0 z, pullback h z⟫_ℝ := by
        congr 1
        funext z
        rw [smul_eq_mul, ENNReal.toReal_ofReal
          (inv_nonneg.mpr (show 0 ≤ height z from Real.sqrt_nonneg _))]

/-- On the disk, a section satisfying the density-adjusted lift relation pulls back
to `height • F`. -/
theorem pullback_of_lift (phi : Core) (F : E → V)
    (hF : ∀ z : B, phi.val (graph z) = height z.val • F z.val) (z : E) (hz : z ∈ B) :
    pullback phi.val z = height z • F z := by
  simp only [pullback, dif_pos hz]
  exact hF ⟨z, hz⟩

/-- (2) The original-Core squared weak identity, transferred to the disk. -/
theorem disk_square_transfer (f0 : Sphere → V) (lambda : ℝ) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (phi : Core) (F : E → V)
    (hF : ∀ z : B, phi.val (graph z) = height z.val • F z.val) :
    (∫ z in B, (height z)⁻¹ *
        ⟪pullback f0 z, pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z⟫_ℝ) =
      lambda ^ 2 * ∫ z in B, ⟪pullback f0 z, F z⟫_ℝ := by
  have hO := Input1OmegaCoreClosure1575.omega_isCore (Input1OmegaCoreClosure1575.omegaCore phi)
  have hO2 := (sphere_pairing_disk f0 hf0 hsq _ (continuous_of_smoothSection hO.1)
    hO.2.1 hO.2.2).2
  have hP2 := (sphere_pairing_disk f0 hf0 hsq phi.val
    (continuous_of_smoothSection phi.property.1) phi.property.2.1 phi.property.2.2).2
  rw [← hO2, Input1OmegaCoreClosure1575.weak_square_testing f0 lambda hweak phi, hP2]
  congr 1
  apply setIntegral_congr_fun Input1OriginalChartArea1559.measurable_B
  intro z hz
  simp only
  rw [pullback_of_lift phi F hF z hz, real_inner_smul_right, ← mul_assoc,
    inv_mul_cancel₀ (height_pos z hz).ne', one_mul]

end Input1DiskSquareTransfer1579
