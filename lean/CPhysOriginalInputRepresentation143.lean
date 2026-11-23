import CPhysCoreEnergyChartDensity114
import CPhysOriginalModeInputAssembly119
import CPhysOriginalInputDensityParseval143
import CPhysOriginalInputDensityTonelli143

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalInputRepresentation143
theorem original_input_representation
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ,
        (KWCPhys363.Rad v n t + KWCPhys363.An n (KWCPhys363.prof v n t)) := by
  have hI := CPhysCoreEnergyChartDensity114.coreElement_norm_sq_chart_density v hv
  have hT := CPhysOriginalInputDensityTonelli143.original_input_density_tonelli v hv
  dsimp only at hI hT
  rw [hI]
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1, ∑' n : ℤ,
          (ENNReal.ofReal (KWCPhys363.square
            (KWCPhys363.radialDeriv v n t h -
              (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) h)) +
          ENNReal.ofReal
            (KWCPhys363.p h *
                KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h) +
              KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) h) /
                KWCPhys363.p h +
              KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / h ^ 2)) := by
      apply lintegral_congr
      intro t
      apply setLIntegral_congr_fun measurableSet_Ioo
      apply Filter.Eventually.of_forall
      intro h hh
      have hP := CPhysOriginalInputDensityParseval143.original_input_density_parseval
        v hv t ⟨h, hh.1, hh.2.le⟩ hh.2
      dsimp only at hP
      exact hP
    _ = _ := hT
    _ = _ := by
      apply tsum_congr
      intro n
      exact CPhysOriginalModeInputAssembly119.original_mode_input_density_assembly v hv n
end CPhysOriginalInputRepresentation143
