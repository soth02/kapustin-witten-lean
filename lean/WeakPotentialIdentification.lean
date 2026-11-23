import WeakPotentialTestingBounded
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
set_option autoImplicit false
namespace KWWeakPotentialIdentification
open KWTargetPerturbation KWDiracKernel KWWeakPotentialTesting MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The singular limit is the original weak field times the actual positive
kernel mass. Separation uses only compact smooth tests on the original R4.
All convergence and reconstruction premises remain explicit. -/
theorem bounded_reconstruction_ae
    (V : ℝ → Point → ℝ) (v w : Point → ℝ) (hw : Integrable w)
    (hv : Continuous v)
    (hVm : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (V epsilon) volume)
    (C : ℝ) (hVb : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), ∀ x, |V epsilon x| ≤ C)
    (hVl : ∀ x, Tendsto (fun epsilon : ℝ => V epsilon x) (𝓝[>] 0) (𝓝 (v x)))
    (hR : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ x, V epsilon x = ∫ y, regularizedMass epsilon (x-y) * w y) :
    v =ᵐ[volume] fun x => kernelMass * w x := by
  apply ae_eq_of_integral_contDiff_smul_eq hv.locallyIntegrable
    (hw.const_mul kernelMass).locallyIntegrable
  intro phi hp hc
  simp only [smul_eq_mul]
  rw [show (∫ x, phi x * (kernelMass * w x)) =
      kernelMass * ∫ x, phi x * w x from by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring]
  exact bounded_reconstruction_test_identity V v w hw hVm C hVb hVl hR phi hp.continuous hc

/-- The normalization is not an arbitrary scalar: it is the positive mass
of the literal four-dimensional regularized kernel already certified in091. -/
theorem normalized_reconstruction_ae
    (V : ℝ → Point → ℝ) (v w : Point → ℝ) (hw : Integrable w)
    (hv : Continuous v)
    (hVm : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (V epsilon) volume)
    (C : ℝ) (hVb : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), ∀ x, |V epsilon x| ≤ C)
    (hVl : ∀ x, Tendsto (fun epsilon : ℝ => V epsilon x) (𝓝[>] 0) (𝓝 (v x)))
    (hR : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ x, V epsilon x = ∫ y, regularizedMass epsilon (x-y) * w y) :
    w =ᵐ[volume] fun x => v x / kernelMass := by
  filter_upwards [bounded_reconstruction_ae V v w hw hv hVm C hVb hVl hR] with x hx
  rw [hx]
  field_simp [kernel_mass_positive.ne']

end KWWeakPotentialIdentification
