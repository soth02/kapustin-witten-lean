import CPhysCoreEnergyIterated114
import CPhysSourceDensityReindex113
import CPhysSphericalLogGradient113
import CPhysSourceValueSmooth114

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysCoreEnergyChartDensity114
theorem coreElement_norm_sq_chart_density
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    let Φ : ℝ → ℝ → ℝ → KWA3StaticSlices.SpatialPoint := fun t h φ =>
      Real.exp t • ![Real.sqrt (1 - h ^ 2) * Real.cos φ,
        Real.sqrt (1 - h ^ 2) * Real.sin φ, h]
    let F : Fin 24 → ℝ → ℝ → ℝ → ℝ := fun k t h φ =>
      Real.exp (t / 2) * KWCPhys363.sourceValue v (Φ t h φ) k
    ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) =
      ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∑ k : Fin 24, ENNReal.ofReal
            ((deriv (fun t' => F k t' h φ) t - F k t h φ / 2) ^ 2 +
              (1 - h ^ 2) * (deriv (fun h' => F k t h' φ) h) ^ 2 +
              (deriv (fun φ' => F k t h φ') φ) ^ 2 / (1 - h ^ 2) +
              (F k t h φ / h) ^ 2) := by
  intro Φ F
  rw [CPhysCoreEnergyIterated114.coreElement_norm_sq_iterated v hv]
  apply lintegral_congr
  intro t
  apply setLIntegral_congr_fun measurableSet_Ioo
  apply Filter.Eventually.of_forall
  intro h hh
  apply lintegral_congr
  intro φ
  rw [CPhysSourceDensityReindex113.spatialDensity_eq_source_sum]
  rw [← ENNReal.ofReal_mul (Real.exp_pos (3 * t)).le, Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact CPhysSphericalLogGradient113.spherical_log_gradient_identity
      (fun q => KWCPhys363.sourceValue v q k)
      (CPhysSourceValueSmooth114.sourceValue_differentiable v hv k)
      t h φ hh.1 hh.2
  · intro k _
    apply mul_nonneg (Real.exp_pos _).le
    exact add_nonneg (Finset.sum_nonneg (fun axis _ => sq_nonneg _)) (sq_nonneg _)
end CPhysCoreEnergyChartDensity114
