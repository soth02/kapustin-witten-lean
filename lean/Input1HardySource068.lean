import ISpecSourceCompletion735
import Input1HardyFatou068
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
open KWKerRealSourceBindCore717 KWISpecSourceCompletion735
open KWKerRealRadialBind718 KWKerRealDomain722
namespace Input1HardySource068

/-- Conversion uses the actual toLp representative, hence only an a.e. equality. -/
theorem core_weighted_integral (xi : Core) :
    ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • (coreL2 xi : Sphere → V) p‖ ^ 2) ∂area
      = ENNReal.ofReal (hardy2 xi) := by
  have hae : (coreL2 xi : Sphere → V) =ᵐ[area] xi.val :=
    ((core_continuous xi).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace xi.val)).coeFn_toLp
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • xi.val p‖ ^ 2) ∂area := by
      apply lintegral_congr_ae
      filter_upwards [hae] with p hp
      rw [hp]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (hardy2_integrable xi)
      (Eventually.of_forall fun p => sq_nonneg ‖(tau p)⁻¹ • xi.val p‖)).symm

theorem hardy_source (h : IAngular) (z : SourceHS735) :
    ∫⁻ p, ENNReal.ofReal (‖(tau p)⁻¹ • (sourceInclusion735 z : Sphere → V) p‖ ^ 2) ∂area
      ≤ ENNReal.ofReal (4 * ‖z‖ ^ 2) := by
  obtain ⟨s, hs, hsz⟩ := mem_closure_iff_seq_limit.mp (sourceEmbed_dense z)
  choose xi hxi using hs
  have hx : Tendsto (fun n => sourceEmbed (xi n)) atTop (𝓝 z) := by
    simpa only [hxi] using hsz
  have hi : Continuous sourceInclusion735 := by
    have he : sourceInclusion735 = fun z => iS (sourceEquiv h z) :=
      funext (sourceInclusion_commutes h)
    rw [he]
    exact iS.continuous.comp (sourceEquiv h).continuous
  have hF : Tendsto (fun n => coreL2 (xi n)) atTop (𝓝 (sourceInclusion735 z)) := by
    simpa only [Function.comp_def, sourceInclusion_core h] using (hi.tendsto z).comp hx
  apply Input1HardyFatou068.lintegral_weighted_sq_le_of_tendsto_Lp
    (fun p => (tau p)⁻¹) continuous_tau.measurable.inv
    (fun n => coreL2 (xi n)) (sourceInclusion735 z) hF
    (fun n => 4 * ‖sourceEmbed (xi n)‖ ^ 2) (4 * ‖z‖ ^ 2)
    (tendsto_const_nhds.mul (hx.norm.pow 2))
  intro n
  rw [core_weighted_integral, sourceEmbed_norm_sq]
  exact ENNReal.ofReal_le_ofReal (h (xi n)).2

end Input1HardySource068
