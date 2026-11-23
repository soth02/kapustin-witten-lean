import WeakPotentialTestingLimit

noncomputable section
set_option autoImplicit false
namespace KWWeakPotentialTesting
open KWTargetPerturbation KWDiracKernel MeasureTheory Set Filter
open scoped Topology

/-- Uniformly bounded potentials pass to the limit against compact tests.
The bound and pointwise limit are explicit quantitative inputs, supplied
by the actual kernel estimates in the eventual consumer. -/
theorem bounded_potential_pairing_limit
    (V : ℝ → Point → ℝ) (v phi : Point → ℝ)
    (hp : Continuous phi) (hc : HasCompactSupport phi)
    (hVm : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (V epsilon) volume)
    (C : ℝ) (hVb : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), ∀ x, |V epsilon x| ≤ C)
    (hVl : ∀ x, Tendsto (fun epsilon : ℝ => V epsilon x) (𝓝[>] 0) (𝓝 (v x))) :
    Tendsto (fun epsilon : ℝ => ∫ x, phi x * V epsilon x)
      (𝓝[>] 0) (𝓝 (∫ x, phi x * v x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : Point => |phi x| * C)
  · filter_upwards [hVm] with epsilon he
    exact hp.aestronglyMeasurable.mul he
  · filter_upwards [hVb] with epsilon he
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)
  · simpa only [Real.norm_eq_abs] using
      (hp.integrable_of_hasCompactSupport hc).norm.mul_const C
  · exact Eventually.of_forall (fun x => tendsto_const_nhds.mul (hVl x))

/-- Two independently proved limiting procedures give the test identity
for the singular potential. No equality to the weak field is an input. -/
theorem bounded_reconstruction_test_identity
    (V : ℝ → Point → ℝ) (v w : Point → ℝ) (hw : Integrable w)
    (hVm : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (V epsilon) volume)
    (C : ℝ) (hVb : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), ∀ x, |V epsilon x| ≤ C)
    (hVl : ∀ x, Tendsto (fun epsilon : ℝ => V epsilon x) (𝓝[>] 0) (𝓝 (v x)))
    (hR : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ x, V epsilon x = ∫ y, regularizedMass epsilon (x-y) * w y)
    (phi : Point → ℝ) (hp : Continuous phi) (hc : HasCompactSupport phi) :
    (∫ x, phi x * v x) = kernelMass * ∫ x, phi x * w x := by
  have hleft := bounded_potential_pairing_limit V v phi hp hc hVm C hVb hVl
  have hright := weak_mass_pairing_limit w phi hw hp hc
  have heq : (fun epsilon : ℝ => ∫ x, phi x * V epsilon x) =ᶠ[𝓝[>] 0]
      (fun epsilon : ℝ => ∫ x, phi x * (∫ y, regularizedMass epsilon (x-y) * w y)) := by
    filter_upwards [hR] with epsilon he
    simp only [he]
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

end KWWeakPotentialTesting
