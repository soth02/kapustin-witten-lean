import WeakPotentialTestingMass

noncomputable section
set_option autoImplicit false
namespace KWWeakPotentialTesting
open KWTargetPerturbation KWDiracKernel MeasureTheory Set Filter
open scoped Topology

/-- The regularized reconstruction converges as a distribution for an L1
field. The approximate-identity theorem is applied only to the smooth test,
never to the rough field. -/
theorem weak_mass_pairing_limit (w phi : Point → ℝ) (hw : Integrable w)
    (hp : Continuous phi) (hc : HasCompactSupport phi) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x, phi x * (∫ y, regularizedMass epsilon (x-y) * w y))
      (𝓝[>] 0) (𝓝 (kernelMass * ∫ x, phi x * w x)) := by
  obtain ⟨C, _, hC⟩ := compact_test_bound phi hp hc
  have hpi : Integrable phi := hp.integrable_of_hasCompactSupport hc
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun (epsilon : ℝ) (y : Point) => w y * testMass epsilon phi y)
    (f := fun y : Point => w y * (kernelMass * phi y))
    (bound := fun y : Point => |w y| * (kernelMass * C))
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon he
      exact hw.aestronglyMeasurable.mul (testMass_integrable epsilon he phi hpi).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon he
      filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (testMass_bound epsilon he phi hp C hC y) (abs_nonneg _))
    (by simpa only [Real.norm_eq_abs] using hw.norm.mul_const (kernelMass * C))
    (Eventually.of_forall (fun y => tendsto_const_nhds.mul
      (regularized_approximate_identity y phi hp hc)))
  have hvalue : (∫ y, w y * (kernelMass * phi y)) = kernelMass * ∫ y, phi y * w y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hvalue] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact (mass_pairing_swap epsilon he w phi hw hp hc).symm

end KWWeakPotentialTesting
