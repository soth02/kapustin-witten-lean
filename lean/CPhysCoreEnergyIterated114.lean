import CPhysCoreEnergySphericalLog113
import CPhysChartIteratedLintegral114
import CSliceJets

set_option autoImplicit false
open MeasureTheory
namespace CPhysCoreEnergyIterated114
theorem coreElement_norm_sq_iterated
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) =
      ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (Real.exp (3 * t)) *
            ENNReal.ofReal (KWA3SliceEnergy.spatialDensity v
              (Real.exp t •
                ![Real.sqrt (1 - h ^ 2) * Real.cos φ,
                  Real.sqrt (1 - h ^ 2) * Real.sin φ, h])) := by
  have hd : Continuous (KWA3SliceEnergy.spatialDensity v) := by
    simpa only [KWCSliceJets.sliceEnergyJet_norm_sq] using
      (KWCSliceJets.sliceEnergyJet_continuous v hv).norm.pow 2
  have hr : Continuous (fun ξ : Fin 3 → ℝ => Real.sqrt (1 - ξ 1 ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 1).pow 2))
  have hs : Continuous (fun ξ : Fin 3 → ℝ =>
      ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
        Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]) :=
    (hr.mul (Real.continuous_cos.comp (continuous_apply 2))).matrixVecCons
      ((hr.mul (Real.continuous_sin.comp (continuous_apply 2))).matrixVecCons
        ((continuous_apply 1).matrixVecCons continuous_const))
  have hchart : Continuous (fun ξ : Fin 3 → ℝ =>
      Real.exp (ξ 0) •
        ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
          Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]) :=
    (Real.continuous_exp.comp (continuous_apply 0)).smul hs
  rw [CPhysCoreEnergySphericalLog113.coreElement_norm_sq_spherical_log v hv]
  apply CPhysChartIteratedLintegral114.chart_lintegral_iterated
  exact (ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).measurable).mul
    (ENNReal.measurable_ofReal.comp (hd.comp hchart).measurable)
end CPhysCoreEnergyIterated114
