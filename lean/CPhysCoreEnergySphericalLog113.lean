import CPhysData
import CPhysConeEnergy
import CPhysSphericalLogLintegral113

set_option autoImplicit false
open MeasureTheory
namespace CPhysCoreEnergySphericalLog113
theorem coreElement_norm_sq_spherical_log
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) =
      ∫⁻ ξ in {ξ : Fin 3 → ℝ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi},
        ENNReal.ofReal (Real.exp (3 * ξ 0)) *
          ENNReal.ofReal (KWA3SliceEnergy.spatialDensity v
            (Real.exp (ξ 0) •
              ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
                Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1])) := by
  rw [KWE3JetCarrier121.coreElement_norm_sq v hv]
  rw [ofReal_integral_eq_lintegral_ofReal
    (KWPhysConeEnergy.spatialDensity_integrable hv)
    (Filter.Eventually.of_forall (KWA3SliceEnergy.spatialDensity_nonneg v))]
  change (∫⁻ z in {z : Fin 3 → ℝ | 0 < z 2},
    ENNReal.ofReal (KWA3SliceEnergy.spatialDensity v z)) = _
  exact CPhysSphericalLogLintegral113.spherical_log_lintegral
    (fun z => ENNReal.ofReal (KWA3SliceEnergy.spatialDensity v z))
end CPhysCoreEnergySphericalLog113
