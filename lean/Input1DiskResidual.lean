import Input1DiskSquareTransfer1579
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1DiskResidual

theorem disk_equation_reduced (f0 : Sphere → V) (lambda : ℝ) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (phi : Core) (F : E → V)
    (hF : ∀ z : B, phi.val (graph z) = height z.val • F z.val) :
    IntegrableOn (fun z => ⟪pullback f0 z,
        (height z)⁻¹ • pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z -
          lambda ^ 2 • F z⟫_ℝ) B ∧
    (∫ z in B, ⟪pullback f0 z,
        (height z)⁻¹ • pullback (Omega (Input1OmegaCoreClosure1575.omegaCore phi)) z -
          lambda ^ 2 • F z⟫_ℝ) = 0 := by
  let q := Omega (Input1OmegaCoreClosure1575.omegaCore phi)
  have hq := Input1OmegaCoreClosure1575.omega_isCore (Input1OmegaCoreClosure1575.omegaCore phi)
  have cq : Continuous q := Input1DiskSquareTransfer1579.continuous_of_smoothSection hq.1
  have cp := Input1DiskSquareTransfer1579.continuous_of_smoothSection phi.property.1
  let g : E → ℝ := fun z => ⟪pullback f0 z, pullback q z⟫_ℝ -
    lambda ^ 2 * ⟪pullback f0 z, pullback phi.val z⟫_ℝ
  have mf := Input1PullbackMeasurable1552.measurable_pullback f0 hf0
  have innerMeas (h : Sphere → V) (ch : Continuous h) :
      Measurable (fun z => ⟪pullback f0 z, pullback h z⟫_ℝ) :=
    continuous_inner.measurable2 mf (Input1PullbackMeasurable1552.measurable_pullback h ch.measurable)
  have mg : Measurable g := (innerMeas q cq).sub (measurable_const.mul (innerMeas phi.val cp))
  have onSphere : (fun p => g (diskCoordinates p)) =ᵐ[area]
      (fun p => ⟪f0 p, q p⟫_ℝ - lambda ^ 2 * ⟪f0 p, phi.val p⟫_ℝ) := by
    filter_upwards [Input1DiskSquareTransfer1579.ae_area_upper] with p hp
    simp only [g, Input1DiskSquareTransfer1579.pullback_diskCoordinates _ p hp]
  have iq := Input1DiskSquareTransfer1579.integrable_pairing f0 hf0 hsq q cq hq.2.1 hq.2.2
  have ip := Input1DiskSquareTransfer1579.integrable_pairing f0 hf0 hsq phi.val cp
    phi.property.2.1 phi.property.2.2
  have im : Integrable g (Measure.map diskCoordinates area) :=
    (integrable_map_measure mg.aestronglyMeasurable measurable_diskCoordinates.aemeasurable).mpr
      ((iq.sub (ip.const_mul (lambda ^ 2))).congr onSphere.symm)
  have zeroSphere : (∫ p, g (diskCoordinates p) ∂area) = 0 := by
    rw [integral_congr_ae onSphere, integral_sub iq (ip.const_mul (lambda ^ 2)), integral_const_mul]
    exact sub_eq_zero.mpr (Input1OmegaCoreClosure1575.weak_square_testing f0 lambda hweak phi)
  let density := fun z : E => ENNReal.ofReal ((height z)⁻¹)
  have md : Measurable density := (continuous_height.measurable.inv).ennreal_ofReal
  have finiteD : ∀ᵐ z ∂(volume.restrict B), density z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have gz (z : E) (hz : z ∈ B) : (density z).toReal • g z =
      ⟪pullback f0 z, (height z)⁻¹ • pullback q z - lambda ^ 2 • F z⟫_ℝ := by
    rw [show (density z).toReal = (height z)⁻¹ from
      ENNReal.toReal_ofReal (inv_nonneg.mpr (height_pos z hz).le)]
    simp only [smul_eq_mul, g, Input1DiskSquareTransfer1579.pullback_of_lift phi F hF z hz,
      inner_sub_right, real_inner_smul_right]
    field_simp [(height_pos z hz).ne']
    ring
  rw [Input1OriginalChartArea1559.original_chart_area] at im
  have idisk := (integrable_withDensity_iff_integrable_smul' md finiteD).mp im
  refine ⟨idisk.congr ((ae_restrict_mem Input1OriginalChartArea1559.measurable_B).mono gz), ?_⟩
  calc
    _ = ∫ z in B, (density z).toReal • g z :=
      setIntegral_congr_fun Input1OriginalChartArea1559.measurable_B (fun z hz => (gz z hz).symm)
    _ = ∫ z, g z ∂((volume.restrict B).withDensity density) :=
      (integral_withDensity_eq_integral_toReal_smul md finiteD g).symm
    _ = ∫ z, g z ∂(Measure.map diskCoordinates area) := by
      rw [Input1OriginalChartArea1559.original_chart_area]
    _ = ∫ p, g (diskCoordinates p) ∂area :=
      integral_map measurable_diskCoordinates.aemeasurable mg.aestronglyMeasurable
    _ = 0 := zeroSphere

end Input1DiskResidual
#print axioms Input1DiskResidual.disk_equation_reduced
