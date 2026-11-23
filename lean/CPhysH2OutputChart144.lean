import CPhysData
import CPhysSphericalLogLintegral113
import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace CPhysH2OutputChart144
theorem h2_norm_sq_lintegral
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
    ∫⁻ z in {z : Fin 3 → ℝ | 0 < z 2},
      ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm_eq_enorm,
    Lp.enorm_toLp]
  have h := eLpNorm_nnreal_pow_eq_lintegral
    (f := KWEnergyStepC3H2Model315.H2 v)
    (μ := KWA3SliceMeasure.spatialMeasure) (p := 2) (by norm_num)
  simpa [KWA3SliceMeasure.spatialMeasure, KWA3SliceCore.spatialH,
    ENNReal.ofReal_pow, ofReal_norm_eq_enorm, ENNReal.rpow_natCast] using h
theorem h2_norm_sq_chart
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
    ∫⁻ ξ in {ξ : Fin 3 → ℝ |
      0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi},
      ENNReal.ofReal (Real.exp (3 * ξ 0)) *
        ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v
          (Real.exp (ξ 0) •
            ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
              Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1])‖ ^ 2) := by
  exact (h2_norm_sq_lintegral v hv hm2).trans
    (CPhysSphericalLogLintegral113.spherical_log_lintegral
      (fun z => ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v z‖ ^ 2)))
end CPhysH2OutputChart144
